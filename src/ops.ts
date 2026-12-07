/**
 * Syntactic operations on first-order ASTs: free-variable collection, capture-avoiding
 * substitution, structural and alpha equality, and signature/sort checking. Most entry
 * points accept either raw `Formula | Term` nodes or typed `Expr` wrappers (`NodeInput`).
 */
import { allocateVarId, isExpr, isVarExpr } from "./build.js";
import type { Expr, VarExpr } from "./build.js";
import { isConstantName, isIdentifier } from "./names.js";
import type { Diagnostic, DiagnosticCode, Formula, Signature, Substitution, Term, Var } from "./types.js";

/** Any AST node (`Formula | Term`) or typed term wrapper (`Expr<any>`). */
export type NodeInput = Formula | Term | Expr<any>;

/** Unwraps a typed `Expr<T>` into its underlying `Term`, leaving raw `Formula | Term` nodes as-is. */
export function toNode(input: Expr<any>): Term;
export function toNode<N extends Formula | Term>(input: N): N;
export function toNode(input: NodeInput): Formula | Term;
export function toNode(input: NodeInput): Formula | Term {
  return isExpr(input) ? input.term : (input as Formula | Term);
}

function unknownKindError(what: string, node: unknown): TypeError {
  const kind = typeof node === "object" && node !== null ? (node as { kind?: unknown }).kind : undefined;
  const shown = typeof kind === "string" ? JSON.stringify(kind) : typeof kind;
  return new TypeError(`Unknown ${what} kind ${shown}`);
}

/** True if `node` is a term (or `Expr`) rather than a formula. */
export function isTerm(node: Formula | Term): node is Term;
export function isTerm(node: NodeInput): node is Term | Expr<any>;
export function isTerm(node: NodeInput): boolean {
  if (typeof node !== "object" || node === null) throw new TypeError("Expected an AST node or Expr");
  const raw = toNode(node);
  if (typeof raw !== "object" || raw === null) throw new TypeError("Expected an AST node");
  return raw.kind === "var" || raw.kind === "fn";
}

// ── Free variables ──────────────────────────────────────────────────────────

/** Free `Var` AST nodes in first-occurrence order, deduplicated by variable identifier (`Var.name`). */
export function freeVarTerms(input: NodeInput): Var[] {
  const node = toNode(input);
  const seen = new Set<string>();
  const out: Var[] = [];
  const boundCounts = new Map<string, number>();

  const visitTerm = (rootTerm: Term): void => {
    const stack: Term[] = [rootTerm];
    while (stack.length > 0) {
      const t = stack.pop()!;
      if (!t || typeof t !== "object") throw new TypeError("Expected a term object");
      if (t.kind === "fn") {
        for (let i = t.args.length - 1; i >= 0; i--) stack.push(t.args[i]!);
      } else if (t.kind === "var") {
        if ((boundCounts.get(t.name) ?? 0) === 0 && !seen.has(t.name)) {
          seen.add(t.name);
          out.push(t);
        }
      } else {
        throw unknownKindError("term", t);
      }
    }
  };

  const visitFormula = (rootFormula: Formula): void => {
    type Task = { readonly kind: "f"; readonly f: Formula } | { readonly kind: "unbind"; readonly v: string; readonly prev: number };
    const stack: Task[] = [{ kind: "f", f: rootFormula }];
    while (stack.length > 0) {
      const task = stack.pop()!;
      if (task.kind === "unbind") {
        if (task.prev === 0) boundCounts.delete(task.v);
        else boundCounts.set(task.v, task.prev);
        continue;
      }
      const f = task.f;
      if (!f || typeof f !== "object") throw new TypeError("Expected a formula object");
      switch (f.kind) {
        case "true":
        case "false":
          break;
        case "pred":
          for (const arg of f.args) visitTerm(arg);
          break;
        case "eq":
          visitTerm(f.left);
          visitTerm(f.right);
          break;
        case "not":
          stack.push({ kind: "f", f: f.arg });
          break;
        case "forall":
        case "exists": {
          const prev = boundCounts.get(f.var) ?? 0;
          boundCounts.set(f.var, prev + 1);
          stack.push({ kind: "unbind", v: f.var, prev });
          stack.push({ kind: "f", f: f.body });
          break;
        }
        case "and":
        case "or":
        case "implies":
        case "iff":
          stack.push({ kind: "f", f: f.right }, { kind: "f", f: f.left });
          break;
        default:
          throw unknownKindError("formula", f);
      }
    }
  };

  if (isTerm(node)) visitTerm(node);
  else visitFormula(node);
  return out;
}

/** Variable identifiers (`Var.name`) that occur free, in first-occurrence order. */
export function freeVars(input: NodeInput): Set<string> {
  return new Set(freeVarTerms(input).map((v) => v.name));
}

/** True if the formula has no free variables (i.e. it is a closed sentence). */
export function isClosed(formula: Formula): boolean {
  return freeVarTerms(formula).length === 0;
}

// ── Substitution ────────────────────────────────────────────────────────────

/** A sort-checked substitution pair replacing `variable` with `replacement`. */
export interface SubstPair<out T = unknown> {
  readonly variable: VarExpr<T>;
  readonly replacement: Expr<T>;
}

/** Accepted substitution specifications: strongly typed `SubstPair[]` or a raw `ReadonlyMap<string, Term>`. */
export type SubstInput = readonly SubstPair[] | Substitution;

/** Build a sort-checked substitution entry (`variable := replacement`). */
export function subst<T>(variable: VarExpr<T>, replacement: Expr<NoInfer<T>>): SubstPair<T> {
  if (!isVarExpr(variable)) {
    throw new TypeError("subst expects a VarExpr as its first argument");
  }
  if (!isExpr(replacement)) {
    throw new TypeError("subst expects a typed Expr as its second argument");
  }
  if (variable.sort.name !== replacement.sort.name) {
    throw new TypeError(
      `sort mismatch in subst for "${variable.label}": expected "${variable.sort.name}", got "${replacement.sort.name}"`,
    );
  }
  return { variable, replacement };
}

function toSubstitutionMap(pairs: SubstInput): Substitution {
  if (pairs instanceof Map) return pairs;
  const map = new Map<string, Term>();
  for (const pair of pairs as readonly SubstPair[]) {
    if (!isVarExpr(pair.variable) || !isExpr(pair.replacement)) {
      throw new TypeError("Invalid substitution entry: expected subst(variable, replacement)");
    }
    if (pair.variable.sort.name !== pair.replacement.sort.name) {
      throw new TypeError(
        `sort mismatch in substitution for "${pair.variable.label}": expected "${pair.variable.sort.name}", got "${pair.replacement.sort.name}"`,
      );
    }
    map.set(pair.variable.id, pair.replacement.term);
  }
  return map;
}

/**
 * Simultaneous capture-avoiding substitution over typed `Expr<T>`, raw `Term`, or `Formula`.
 * Returns the original node reference unchanged when no free target variables occur.
 */
export function substitute<T>(node: Expr<T>, pairs: SubstInput): Expr<T>;
export function substitute(node: Term, pairs: SubstInput): Term;
export function substitute(node: Formula, pairs: SubstInput): Formula;
export function substitute<T>(node: Expr<T> | Term | Formula, pairs: SubstInput): Expr<T> | Term | Formula {
  const map = toSubstitutionMap(pairs);
  if (map.size === 0) {
    // Still validate AST node kinds even on an empty substitution.
    freeVarTerms(node);
    return node;
  }
  if (isExpr(node)) {
    const nextTerm = substTerm(node.term, map);
    return nextTerm === node.term ? node : { kind: "expr", term: nextTerm, sort: node.sort };
  }
  return isTerm(node) ? substTerm(node, map) : substFormula(node, map);
}

function substTerm(t: Term, map: Substitution): Term {
  if (!t || typeof t !== "object") throw new TypeError("Expected a term object");
  if (t.kind === "var") {
    const replacement = map.get(t.name);
    if (!replacement) return t;
    const repSort = replacement.sort;
    if (repSort !== undefined && repSort !== t.sort) {
      throw new TypeError(
        `sort mismatch in substitution for "${t.label ?? t.name}": expected "${t.sort}", got "${repSort}"`,
      );
    }
    return replacement;
  }
  if (t.kind !== "fn") throw unknownKindError("term", t);
  if (t.args.length === 0) return t;
  let changed = false;
  const nextArgs = t.args.map((arg) => {
    const next = substTerm(arg, map);
    if (next !== arg) changed = true;
    return next;
  });
  if (!changed) return t;
  return t.sort !== undefined
    ? { kind: "fn", name: t.name, args: nextArgs, sort: t.sort }
    : { kind: "fn", name: t.name, args: nextArgs };
}

function precomputeFreeSets(root: Formula): WeakMap<Formula, ReadonlySet<string>> {
  const freeByNode = new WeakMap<Formula, ReadonlySet<string>>();
  const termFree = (rootTerm: Term, acc: Set<string>): void => {
    const stack: Term[] = [rootTerm];
    while (stack.length > 0) {
      const t = stack.pop()!;
      if (!t || typeof t !== "object") throw new TypeError("Expected a term object");
      if (t.kind === "var") acc.add(t.name);
      else if (t.kind === "fn") {
        for (let i = t.args.length - 1; i >= 0; i--) stack.push(t.args[i]!);
      } else throw unknownKindError("term", t);
    }
  };

  const work: Array<{ stage: 0 | 1; f: Formula }> = [{ stage: 0, f: root }];
  while (work.length > 0) {
    const cur = work.pop()!;
    const f = cur.f;
    if (!f || typeof f !== "object") throw new TypeError("Expected a formula object");
    if (freeByNode.has(f)) continue;
    if (cur.stage === 1) {
      let res: Set<string>;
      if (f.kind === "not") {
        res = new Set(freeByNode.get(f.arg)!);
      } else if (f.kind === "forall" || f.kind === "exists") {
        res = new Set(freeByNode.get(f.body)!);
        res.delete(f.var);
      } else {
        const bin = f as Extract<Formula, { kind: "and" | "or" | "implies" | "iff" }>;
        res = new Set(freeByNode.get(bin.left)!);
        for (const id of freeByNode.get(bin.right)!) res.add(id);
      }
      freeByNode.set(f, res);
      continue;
    }
    switch (f.kind) {
      case "true":
      case "false":
        freeByNode.set(f, new Set());
        break;
      case "pred": {
        const res = new Set<string>();
        for (const arg of f.args) termFree(arg, res);
        freeByNode.set(f, res);
        break;
      }
      case "eq": {
        const res = new Set<string>();
        termFree(f.left, res);
        termFree(f.right, res);
        freeByNode.set(f, res);
        break;
      }
      case "not":
        work.push({ stage: 1, f }, { stage: 0, f: f.arg });
        break;
      case "forall":
      case "exists":
        work.push({ stage: 1, f }, { stage: 0, f: f.body });
        break;
      case "and":
      case "or":
      case "implies":
      case "iff":
        work.push({ stage: 1, f }, { stage: 0, f: f.right }, { stage: 0, f: f.left });
        break;
      default:
        throw unknownKindError("formula", f);
    }
  }
  return freeByNode;
}

function substFormula(f: Formula, map: Substitution): Formula {
  const freeByNode = precomputeFreeSets(f);
  const replacementFreeCache = new WeakMap<Term, ReadonlySet<string>>();
  const freeOfReplacement = (t: Term): ReadonlySet<string> => {
    let s = replacementFreeCache.get(t);
    if (!s) {
      s = freeVars(t);
      replacementFreeCache.set(t, s);
    }
    return s;
  };

  type SubstFrame =
    | { stage: 0; node: Formula; curMap: Substitution }
    | { stage: 1; kind: "not"; orig: Extract<Formula, { kind: "not" }> }
    | { stage: 1; kind: "quant"; orig: Extract<Formula, { kind: "forall" | "exists" }>; varName: string }
    | { stage: 1; kind: "bin"; orig: Extract<Formula, { kind: "and" | "or" | "implies" | "iff" }> };

  const work: SubstFrame[] = [{ stage: 0, node: f, curMap: map }];
  const results: Formula[] = [];

  while (work.length > 0) {
    const frame = work.pop()!;
    if (frame.stage === 1) {
      if (frame.kind === "not") {
        const arg = results.pop()!;
        results.push(arg === frame.orig.arg ? frame.orig : { kind: "not", arg });
      } else if (frame.kind === "quant") {
        const body = results.pop()!;
        const orig = frame.orig;
        if (frame.varName === orig.var && body === orig.body) {
          results.push(orig);
        } else {
          results.push(
            orig.label !== undefined
              ? { kind: orig.kind, var: frame.varName, sort: orig.sort, label: orig.label, body }
              : { kind: orig.kind, var: frame.varName, sort: orig.sort, body },
          );
        }
      } else {
        const right = results.pop()!;
        const left = results.pop()!;
        const orig = frame.orig;
        results.push(left === orig.left && right === orig.right ? orig : { kind: orig.kind, left, right });
      }
      continue;
    }

    const { node, curMap } = frame;
    switch (node.kind) {
      case "true":
      case "false":
        results.push(node);
        break;
      case "pred": {
        let changed = false;
        const nextArgs = node.args.map((arg) => {
          const next = substTerm(arg, curMap);
          if (next !== arg) changed = true;
          return next;
        });
        results.push(changed ? { kind: "pred", name: node.name, args: nextArgs } : node);
        break;
      }
      case "eq": {
        const left = substTerm(node.left, curMap);
        const right = substTerm(node.right, curMap);
        results.push(left === node.left && right === node.right ? node : { kind: "eq", left, right });
        break;
      }
      case "not":
        work.push({ stage: 1, kind: "not", orig: node }, { stage: 0, node: node.arg, curMap });
        break;
      case "forall":
      case "exists": {
        const free = freeByNode.get(node.body) ?? freeVars(node.body);
        const relevant = new Map<string, Term>();
        const incoming = new Set<string>();
        for (const [id, replacement] of curMap) {
          if (id === node.var || !free.has(id)) continue;
          relevant.set(id, replacement);
          for (const mentioned of freeOfReplacement(replacement)) incoming.add(mentioned);
        }
        if (relevant.size === 0) {
          results.push(node);
          break;
        }
        if (!incoming.has(node.var)) {
          work.push(
            { stage: 1, kind: "quant", orig: node, varName: node.var },
            { stage: 0, node: node.body, curMap: relevant },
          );
          break;
        }
        const avoid = new Set<string>(free);
        for (const id of incoming) avoid.add(id);
        avoid.add(node.var);
        const renamed = allocateVarId(avoid);
        const renamedVar: Var =
          node.label !== undefined
            ? { kind: "var", name: renamed, sort: node.sort, label: node.label }
            : { kind: "var", name: renamed, sort: node.sort };
        relevant.set(node.var, renamedVar);
        work.push(
          { stage: 1, kind: "quant", orig: node, varName: renamed },
          { stage: 0, node: node.body, curMap: relevant },
        );
        break;
      }
      case "and":
      case "or":
      case "implies":
      case "iff":
        work.push(
          { stage: 1, kind: "bin", orig: node },
          { stage: 0, node: node.right, curMap },
          { stage: 0, node: node.left, curMap },
        );
        break;
      default:
        throw unknownKindError("formula", node);
    }
  }

  return results[0]!;
}

// ── Structural & Alpha Equality ─────────────────────────────────────────────

/**
 * Structural equality: exact AST shape, including variable identifiers and sort annotations.
 * Display `label`s on variables and quantifiers are not compared.
 */
const VALID_NODE_KINDS = new Set([
  "var",
  "fn",
  "true",
  "false",
  "pred",
  "eq",
  "not",
  "and",
  "or",
  "implies",
  "iff",
  "forall",
  "exists",
]);

export function equals(aInput: NodeInput, bInput: NodeInput): boolean {
  const stack: Array<[Formula | Term, Formula | Term]> = [[toNode(aInput), toNode(bInput)]];
  while (stack.length > 0) {
    const [a, b] = stack.pop()!;
    if (!a || typeof a !== "object") throw new TypeError("Expected an AST node");
    if (!b || typeof b !== "object") throw new TypeError("Expected an AST node");
    if (typeof a.kind !== "string" || !VALID_NODE_KINDS.has(a.kind)) throw unknownKindError("AST", a);
    if (typeof b.kind !== "string" || !VALID_NODE_KINDS.has(b.kind)) throw unknownKindError("AST", b);
    if (a === b) continue;
    if (a.kind !== b.kind) return false;
    switch (a.kind) {
      case "true":
      case "false":
        break;
      case "var": {
        const other = b as typeof a;
        if (a.name !== other.name || a.sort !== other.sort) return false;
        break;
      }
      case "fn": {
        const other = b as typeof a;
        if (a.name !== other.name || a.sort !== other.sort || a.args.length !== other.args.length) return false;
        for (let i = a.args.length - 1; i >= 0; i--) stack.push([a.args[i]!, other.args[i]!]);
        break;
      }
      case "pred": {
        const other = b as typeof a;
        if (a.name !== other.name || a.args.length !== other.args.length) return false;
        for (let i = a.args.length - 1; i >= 0; i--) stack.push([a.args[i]!, other.args[i]!]);
        break;
      }
      case "eq": {
        const other = b as typeof a;
        stack.push([a.right, other.right], [a.left, other.left]);
        break;
      }
      case "not":
        stack.push([a.arg, (b as typeof a).arg]);
        break;
      case "forall":
      case "exists": {
        const other = b as typeof a;
        if (a.var !== other.var || a.sort !== other.sort) return false;
        stack.push([a.body, other.body]);
        break;
      }
      case "and":
      case "or":
      case "implies":
      case "iff": {
        const other = b as typeof a;
        stack.push([a.right, other.right], [a.left, other.left]);
        break;
      }
      default:
        throw unknownKindError("AST", a);
    }
  }
  return true;
}

/**
 * Canonical string identical for two nodes iff they are alpha-equivalent
 * (equal up to bound-variable renaming while preserving bound-variable sorts).
 */
export function key(input: NodeInput): string {
  const node = toNode(input);
  const bound: string[] = [];
  const q = (s: string): string => JSON.stringify(s);

  const termKey = (t: Term): string => {
    if (!t || typeof t !== "object") throw new TypeError("Expected a term object");
    if (t.kind === "fn") {
      const sortTag = t.sort !== undefined ? `:${q(t.sort)}` : "";
      return `${q(t.name)}${sortTag}(${t.args.map(termKey).join(",")})`;
    }
    if (t.kind !== "var") throw unknownKindError("term", t);
    const index = bound.lastIndexOf(t.name);
    return index === -1 ? `?${q(t.name)}:${q(t.sort)}` : `#${bound.length - 1 - index}`;
  };

  if (isTerm(node)) return termKey(node);

  type KeyFrame =
    | { stage: 0; f: Formula }
    | { stage: 1; kind: "not" }
    | { stage: 1; kind: "quant"; qTag: string; sort: string }
    | { stage: 1; kind: "bin"; op: string };

  const work: KeyFrame[] = [{ stage: 0, f: node }];
  const out: string[] = [];
  while (work.length > 0) {
    const frame = work.pop()!;
    if (frame.stage === 1) {
      if (frame.kind === "not") {
        out.push(`~(${out.pop()!})`);
      } else if (frame.kind === "quant") {
        bound.pop();
        out.push(`${frame.qTag}:${q(frame.sort)}(${out.pop()!})`);
      } else {
        const r = out.pop()!;
        const l = out.pop()!;
        out.push(`${frame.op}(${l},${r})`);
      }
      continue;
    }
    const f = frame.f;
    if (!f || typeof f !== "object") throw new TypeError("Expected a formula object");
    switch (f.kind) {
      case "true":
        out.push("T");
        break;
      case "false":
        out.push("F");
        break;
      case "pred":
        out.push(`P${q(f.name)}(${f.args.map(termKey).join(",")})`);
        break;
      case "eq":
        out.push(`=(${termKey(f.left)},${termKey(f.right)})`);
        break;
      case "not":
        work.push({ stage: 1, kind: "not" }, { stage: 0, f: f.arg });
        break;
      case "forall":
      case "exists":
        bound.push(f.var);
        work.push({ stage: 1, kind: "quant", qTag: f.kind === "forall" ? "A" : "E", sort: f.sort }, { stage: 0, f: f.body });
        break;
      case "and":
      case "or":
      case "implies":
      case "iff":
        work.push({ stage: 1, kind: "bin", op: f.kind }, { stage: 0, f: f.right }, { stage: 0, f: f.left });
        break;
      default:
        throw unknownKindError("formula", f);
    }
  }
  return out[0]!;
}

/** Equality up to bound-variable renaming (`∀x: S. P(x)` equals `∀y: S. P(y)`). */
export function alphaEquals(a: NodeInput, b: NodeInput): boolean {
  return key(a) === key(b);
}

// ── Signature & Sort Checking ───────────────────────────────────────────────

/**
 * Collects diagnostics for `input` instead of throwing; an empty array means nothing was found.
 * Without `sig`, it checks name legality and variable sort consistency: a bound occurrence must
 * match its binder's sort, a free variable must keep one sort, and equality sides must agree
 * when both sorts are known. With `sig`, it also reports undeclared sorts and symbols, functions
 * used as predicates (and vice versa), arity mismatches, and argument or return sorts that differ
 * from the declaration. Reports at most one diagnostic per `(code, symbol)` pair, so later
 * problems with the same code on the same symbol are dropped.
 */
export function check(input: NodeInput, sig?: Signature): Diagnostic[] {
  const node = toNode(input);
  const out: Diagnostic[] = [];
  const reported = new Set<string>();

  const report = (code: DiagnosticCode, symbol: string, message: string): void => {
    const id = `${code}:${symbol}`;
    if (reported.has(id)) return;
    reported.add(id);
    out.push({ code, symbol, message });
  };

  const boundStack: { readonly id: string; readonly sort: string }[] = [];
  const freeSortById = new Map<string, string>();

  const checkSortName = (sortName: string): void => {
    if (!isIdentifier(sortName)) {
      report("invalid-name", sortName, `"${sortName}" is not a valid sort name`);
      return;
    }
    if (sig && !sig.sorts.has(sortName)) {
      report("unknown-sort", sortName, `Sort "${sortName}" is not declared in the signature`);
    }
  };

  const findBoundSort = (varId: string): string | undefined => {
    for (let i = boundStack.length - 1; i >= 0; i--) {
      if (boundStack[i]!.id === varId) return boundStack[i]!.sort;
    }
    return undefined;
  };

  const visitTerm = (t: Term): string | undefined => {
    if (!t || typeof t !== "object") {
      report("malformed", "", "Expected a term object");
      return undefined;
    }
    if (t.kind === "var") {
      if (!isIdentifier(t.name)) {
        report("invalid-name", t.name, `"${t.name}" is not a valid variable identifier`);
      }
      if (t.label !== undefined && !isIdentifier(t.label)) {
        report("invalid-name", t.label, `"${t.label}" is not a valid variable label`);
      }
      checkSortName(t.sort);

      const boundSort = findBoundSort(t.name);
      if (boundSort !== undefined) {
        if (t.sort !== boundSort) {
          const sym = t.label ?? t.name;
          report(
            "sort-mismatch",
            sym,
            `Variable "${sym}" has sort "${t.sort}" at use site, but its binder declared sort "${boundSort}"`,
          );
        }
        return boundSort;
      }

      const prevFreeSort = freeSortById.get(t.name);
      if (prevFreeSort !== undefined && prevFreeSort !== t.sort) {
        const sym = t.label ?? t.name;
        report(
          "sort-mismatch",
          sym,
          `Free variable "${sym}" appears with conflicting sorts "${prevFreeSort}" and "${t.sort}"`,
        );
      } else {
        freeSortById.set(t.name, t.sort);
      }
      return t.sort;
    }

    if (t.kind !== "fn") {
      const k = typeof (t as { kind?: unknown }).kind === "string" ? (t as { kind: string }).kind : "";
      report("malformed", k, `Unknown term kind ${JSON.stringify(k)}`);
      return undefined;
    }

    const isConst = t.args.length === 0;
    if (!(isConst ? isConstantName(t.name) : isIdentifier(t.name))) {
      report("invalid-name", t.name, `"${t.name}" is not a valid ${isConst ? "constant" : "function"} name`);
    }
    if (t.sort !== undefined) checkSortName(t.sort);

    const decl = sig?.fns.get(t.name);
    if (sig && !decl) {
      if (sig.preds.has(t.name)) {
        report("wrong-kind", t.name, `"${t.name}" is declared as a predicate but used as a function`);
      } else {
        report("unknown-symbol", t.name, `"${t.name}" is not declared in the signature`);
      }
    } else if (decl && decl.args.length !== t.args.length) {
      report(
        "arity-mismatch",
        t.name,
        `"${t.name}" takes ${decl.args.length} argument${decl.args.length === 1 ? "" : "s"}, got ${t.args.length}`,
      );
    }

    const argSorts = t.args.map(visitTerm);

    if (!sig || !decl) return t.sort;

    if (decl.args.length === t.args.length) {
      for (let i = 0; i < argSorts.length; i++) {
        const actual = argSorts[i];
        const expected = decl.args[i]!;
        if (actual !== undefined && actual !== expected) {
          report(
            "sort-mismatch",
            t.name,
            `Argument ${i + 1} of "${t.name}" has sort "${actual}", expected "${expected}"`,
          );
        }
      }
    }

    if (t.sort !== undefined && t.sort !== decl.ret) {
      report("sort-mismatch", t.name, `"${t.name}" has return sort "${t.sort}", expected "${decl.ret}"`);
    }
    return decl.ret;
  };

  const visitFormula = (rootFormula: Formula): void => {
    type CheckTask = { readonly kind: "f"; readonly f: Formula } | { readonly kind: "pop" };
    const stack: CheckTask[] = [{ kind: "f", f: rootFormula }];
    while (stack.length > 0) {
      const task = stack.pop()!;
      if (task.kind === "pop") {
        boundStack.pop();
        continue;
      }
      const f = task.f;
      if (!f || typeof f !== "object") {
        report("malformed", "", "Expected a formula object");
        continue;
      }
      switch (f.kind) {
        case "true":
        case "false":
          break;
        case "pred": {
          if (!isIdentifier(f.name)) {
            report("invalid-name", f.name, `"${f.name}" is not a valid predicate name`);
          }
          const paramSorts = sig?.preds.get(f.name);
          if (sig && !paramSorts) {
            if (sig.fns.has(f.name)) {
              report("wrong-kind", f.name, `"${f.name}" is declared as a function but used as a predicate`);
            } else {
              report("unknown-symbol", f.name, `"${f.name}" is not declared in the signature`);
            }
          } else if (paramSorts && paramSorts.length !== f.args.length) {
            report(
              "arity-mismatch",
              f.name,
              `"${f.name}" takes ${paramSorts.length} argument${paramSorts.length === 1 ? "" : "s"}, got ${f.args.length}`,
            );
          }
          const argSorts = f.args.map(visitTerm);
          if (paramSorts && paramSorts.length === f.args.length) {
            for (let i = 0; i < argSorts.length; i++) {
              const actual = argSorts[i];
              const expected = paramSorts[i]!;
              if (actual !== undefined && actual !== expected) {
                report(
                  "sort-mismatch",
                  f.name,
                  `Argument ${i + 1} of "${f.name}" has sort "${actual}", expected "${expected}"`,
                );
              }
            }
          }
          break;
        }
        case "eq": {
          const leftSort = visitTerm(f.left);
          const rightSort = visitTerm(f.right);
          if (leftSort !== undefined && rightSort !== undefined && leftSort !== rightSort) {
            report("sort-mismatch", "=", `Equality compares sort "${leftSort}" with "${rightSort}"`);
          }
          break;
        }
        case "not":
          stack.push({ kind: "f", f: f.arg });
          break;
        case "forall":
        case "exists": {
          if (!isIdentifier(f.var)) {
            report("invalid-name", f.var, `"${f.var}" is not a valid variable identifier`);
          }
          if (f.label !== undefined && !isIdentifier(f.label)) {
            report("invalid-name", f.label, `"${f.label}" is not a valid variable label`);
          }
          checkSortName(f.sort);
          boundStack.push({ id: f.var, sort: f.sort });
          stack.push({ kind: "pop" }, { kind: "f", f: f.body });
          break;
        }
        case "and":
        case "or":
        case "implies":
        case "iff":
          stack.push({ kind: "f", f: f.right }, { kind: "f", f: f.left });
          break;
        default: {
          const k = typeof (f as { kind?: unknown }).kind === "string" ? (f as { kind: string }).kind : "";
          report("malformed", k, `Unknown formula kind ${JSON.stringify(k)}`);
        }
      }
    }
  };

  if (isTerm(node)) visitTerm(node);
  else visitFormula(node);
  return out;
}
