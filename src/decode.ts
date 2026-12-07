/**
 * Safe decoding of formulas from untyped data such as parsed JSON. The input
 * is validated node by node against the AST shapes in `types.ts`, rebuilt from
 * known fields only, and then checked against an optional signature with
 * `check()`, so the result is either a well-formed `Formula` or a list of
 * diagnostics, never an exception.
 */
import { check, freeVarTerms } from "./ops.js";
import type { Diagnostic, DiagnosticPath, Formula, Signature, Term } from "./types.js";

/** Options for `decodeFormula()`. */
export interface DecodeOptions {
  /** Report each free variable as a `free-variable` diagnostic, requiring a closed sentence. Default: `false`. */
  readonly requireClosed?: boolean;
  /** Maximum nesting depth of formula and term nodes. Deeper input is rejected. Default: 256. */
  readonly maxDepth?: number;
  /** Maximum number of AST nodes decoded across the input graph (rejects exponential shared DAGs). Default: 10_000. */
  readonly maxNodes?: number;
  /** Maximum number of diagnostics collected before stopping early. Default: 256. */
  readonly maxDiagnostics?: number;
}

/** Outcome of `decodeFormula()`. */
export type DecodeResult =
  | { readonly ok: true; readonly formula: Formula }
  | { readonly ok: false; readonly diagnostics: Diagnostic[] };

const CONNECTIVES = new Set(["and", "or", "implies", "iff"]);
const QUANTIFIERS = new Set(["forall", "exists"]);

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function describe(value: unknown): string {
  if (value === null) return "null";
  if (Array.isArray(value)) return "an array";
  return typeof value === "string" ? `the string ${JSON.stringify(value)}` : `a ${typeof value}`;
}

/**
 * Decode `input` (for example the result of `JSON.parse`) into a `Formula`.
 *
 * Structural problems (a missing or mistyped field, an unknown `kind`, nesting
 * deeper than `maxDepth`) are reported as `malformed` diagnostics whose `path`
 * locates the offending value. A structurally valid formula is then passed to
 * `check(formula, sig)`, and with `requireClosed` its free variables are
 * reported too. Unknown extra fields are ignored and dropped from the result.
 */
export function decodeFormula(input: unknown, sig?: Signature, options: DecodeOptions = {}): DecodeResult {
  const maxDepth = options.maxDepth ?? 256;
  const maxNodes = options.maxNodes ?? 10_000;
  const maxDiagnostics = options.maxDiagnostics ?? 256;
  if (typeof maxDepth !== "number" || !Number.isSafeInteger(maxDepth) || maxDepth < 0) {
    throw new RangeError(`maxDepth must be a non-negative safe integer, got ${String(options.maxDepth)}`);
  }
  if (typeof maxNodes !== "number" || !Number.isSafeInteger(maxNodes) || maxNodes < 1) {
    throw new RangeError(`maxNodes must be a positive safe integer, got ${String(options.maxNodes)}`);
  }
  if (typeof maxDiagnostics !== "number" || !Number.isSafeInteger(maxDiagnostics) || maxDiagnostics < 1) {
    throw new RangeError(`maxDiagnostics must be a positive safe integer, got ${String(options.maxDiagnostics)}`);
  }

  const diagnostics: Diagnostic[] = [];
  const active = new Set<object>();
  let visitedNodes = 0;

  const pushDiagnostic = (diag: Diagnostic): void => {
    if (diagnostics.length < maxDiagnostics) diagnostics.push(diag);
  };

  const malformed = (path: DiagnosticPath, symbol: string, message: string): undefined => {
    pushDiagnostic({ code: "malformed", symbol, message, path });
    return undefined;
  };

  const safeSymbol = (value: unknown): string => (typeof value === "string" ? value : "");

  /** A required string field; `undefined` after reporting when missing or mistyped. */
  const str = (node: Record<string, unknown>, name: string, path: DiagnosticPath): string | undefined => {
    const value = node[name];
    if (typeof value === "string") return value;
    return malformed([...path, name], name, `Field "${name}" must be a string, got ${describe(value)}`);
  };

  /** An optional string field: `null` when absent, `undefined` after reporting when mistyped. */
  const optStr = (node: Record<string, unknown>, name: string, path: DiagnosticPath): string | null | undefined =>
    node[name] === undefined ? null : str(node, name, path);

  /** A required array field; `undefined` after reporting when missing or mistyped. */
  const arr = (node: Record<string, unknown>, name: string, path: DiagnosticPath): unknown[] | undefined => {
    const value = node[name];
    if (Array.isArray(value)) return value;
    return malformed([...path, name], name, `Field "${name}" must be an array, got ${describe(value)}`);
  };

  const enterObject = (value: Record<string, unknown>, path: DiagnosticPath, depth: number): boolean => {
    if (diagnostics.length >= maxDiagnostics) return false;
    if (active.has(value)) {
      malformed(path, "", "Cyclic AST object reference is not allowed");
      return false;
    }
    if (depth > maxDepth) {
      malformed(path, "", `Nesting deeper than ${maxDepth} levels`);
      return false;
    }
    if (++visitedNodes > maxNodes) {
      malformed(path, "", `Formula exceeds maximum node count (${maxNodes})`);
      return false;
    }
    return true;
  };

  const decodeTerm = (value: unknown, path: DiagnosticPath, depth: number): Term | undefined => {
    if (diagnostics.length >= maxDiagnostics) return undefined;
    if (!isRecord(value)) return malformed(path, "", `Expected a term object, got ${describe(value)}`);
    if (!enterObject(value, path, depth)) return undefined;
    active.add(value);
    try {
      if (value.kind === "var") {
        const name = str(value, "name", path);
        const sortName = str(value, "sort", path);
        const label = optStr(value, "label", path);
        if (name === undefined || sortName === undefined || label === undefined) return undefined;
        return label === null ? { kind: "var", name, sort: sortName } : { kind: "var", name, sort: sortName, label };
      }
      if (value.kind === "fn") {
        const name = str(value, "name", path);
        const rawArgs = arr(value, "args", path);
        const sortName = optStr(value, "sort", path);
        const args = rawArgs === undefined ? undefined : decodeTerms(rawArgs, [...path, "args"], depth);
        if (name === undefined || args === undefined || sortName === undefined) return undefined;
        const decl = sig?.fns.get(name);
        const resolvedSort = sortName ?? (decl && decl.args.length === args.length ? decl.ret : null);
        return resolvedSort === null ? { kind: "fn", name, args } : { kind: "fn", name, args, sort: resolvedSort };
      }
      return malformed(
        [...path, "kind"],
        safeSymbol(value.kind),
        `Unknown term kind ${describe(value.kind)}; expected "var" or "fn"`,
      );
    } finally {
      active.delete(value);
    }
  };

  const decodeTerms = (values: readonly unknown[], path: DiagnosticPath, depth: number): Term[] | undefined => {
    if (active.has(values as object)) {
      return malformed(path, "", "Cyclic AST array reference is not allowed");
    }
    active.add(values as object);
    try {
      const out: Term[] = [];
      let ok = true;
      for (let i = 0; i < values.length; i++) {
        if (diagnostics.length >= maxDiagnostics) {
          ok = false;
          break;
        }
        if (!Object.hasOwn(values, i)) {
          malformed([...path, i], "", "Sparse array element is not allowed");
          ok = false;
          continue;
        }
        const term = decodeTerm(values[i], [...path, i], depth + 1);
        if (term === undefined) ok = false;
        else out.push(term);
      }
      return ok ? out : undefined;
    } finally {
      active.delete(values as object);
    }
  };

  const decode = (value: unknown, path: DiagnosticPath, depth: number): Formula | undefined => {
    if (diagnostics.length >= maxDiagnostics) return undefined;
    if (!isRecord(value)) return malformed(path, "", `Expected a formula object, got ${describe(value)}`);
    if (!enterObject(value, path, depth)) return undefined;
    active.add(value);
    try {
      const kind = value.kind;
      if (kind === "true" || kind === "false") return { kind };
      if (kind === "pred") {
        const name = str(value, "name", path);
        const rawArgs = arr(value, "args", path);
        const args = rawArgs === undefined ? undefined : decodeTerms(rawArgs, [...path, "args"], depth);
        if (name === undefined || args === undefined) return undefined;
        return { kind, name, args };
      }
      if (kind === "eq") {
        const left = decodeTerm(value.left, [...path, "left"], depth + 1);
        const right = decodeTerm(value.right, [...path, "right"], depth + 1);
        if (left === undefined || right === undefined) return undefined;
        return { kind, left, right };
      }
      if (kind === "not") {
        const arg = decode(value.arg, [...path, "arg"], depth + 1);
        return arg === undefined ? undefined : { kind, arg };
      }
      if (typeof kind === "string" && CONNECTIVES.has(kind)) {
        const left = decode(value.left, [...path, "left"], depth + 1);
        const right = decode(value.right, [...path, "right"], depth + 1);
        if (left === undefined || right === undefined) return undefined;
        return { kind: kind as "and" | "or" | "implies" | "iff", left, right };
      }
      if (typeof kind === "string" && QUANTIFIERS.has(kind)) {
        const variable = str(value, "var", path);
        const sortName = str(value, "sort", path);
        const label = optStr(value, "label", path);
        const body = decode(value.body, [...path, "body"], depth + 1);
        if (variable === undefined || sortName === undefined || label === undefined || body === undefined) {
          return undefined;
        }
        const q = kind as "forall" | "exists";
        return label === null
          ? { kind: q, var: variable, sort: sortName, body }
          : { kind: q, var: variable, sort: sortName, label, body };
      }
      return malformed(
        [...path, "kind"],
        safeSymbol(kind),
        `Unknown formula kind ${describe(kind)}; expected one of true, false, pred, eq, not, and, or, implies, iff, forall, exists`,
      );
    } finally {
      active.delete(value);
    }
  };

  const formula = decode(input, [], 0);
  if (formula === undefined) return { ok: false, diagnostics };

  for (const diag of check(formula, sig)) {
    pushDiagnostic(diag);
    if (diagnostics.length >= maxDiagnostics) break;
  }
  if (options.requireClosed && diagnostics.length < maxDiagnostics) {
    for (const v of freeVarTerms(formula)) {
      const name = v.label ?? v.name;
      pushDiagnostic({ code: "free-variable", symbol: name, message: `Variable "${name}" is not bound by a quantifier` });
      if (diagnostics.length >= maxDiagnostics) break;
    }
  }
  return diagnostics.length > 0 ? { ok: false, diagnostics } : { ok: true, formula };
}
