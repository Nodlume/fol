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

/** True if `node` is a term (or `Expr`) rather than a formula. */
export function isTerm(node: Formula | Term): node is Term;
export function isTerm(node: NodeInput): node is Term | Expr<any>;
export function isTerm(node: NodeInput): boolean {
  const raw = toNode(node);
  return raw.kind === "var" || raw.kind === "fn";
}

// ── Free variables ──────────────────────────────────────────────────────────

/** Free `Var` AST nodes in first-occurrence order, deduplicated by variable identifier (`Var.name`). */
export function freeVarTerms(input: NodeInput): Var[] {
  const node = toNode(input);
  const seen = new Set<string>();
  const out: Var[] = [];
  const bound: string[] = [];

  const visitTerm = (t: Term): void => {
    if (t.kind === "fn") {
      for (const arg of t.args) visitTerm(arg);
    } else if (!bound.includes(t.name) && !seen.has(t.name)) {
      seen.add(t.name);
      out.push(t);
    }
  };

  const visitFormula = (f: Formula): void => {
    switch (f.kind) {
      case "true":
      case "false":
        return;
      case "pred":
        for (const arg of f.args) visitTerm(arg);
        return;
      case "eq":
        visitTerm(f.left);
        visitTerm(f.right);
        return;
      case "not":
        visitFormula(f.arg);
        return;
      case "forall":
      case "exists":
        bound.push(f.var);
        visitFormula(f.body);
        bound.pop();
        return;
      default:
        visitFormula(f.left);
        visitFormula(f.right);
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
  if (map.size === 0) return node;
  if (isExpr(node)) {
    const nextTerm = substTerm(node.term, map);
    return nextTerm === node.term ? node : { kind: "expr", term: nextTerm, sort: node.sort };
  }
  return isTerm(node) ? substTerm(node, map) : substFormula(node, map);
}

function substTerm(t: Term, map: Substitution): Term {
  if (t.kind === "var") {
    const replacement = map.get(t.name);
    if (!replacement) return t;
    const repSort = replacement.kind === "var" ? replacement.sort : replacement.sort;
    if (repSort !== undefined && repSort !== t.sort) {
      throw new TypeError(
        `sort mismatch in substitution for "${t.label ?? t.name}": expected "${t.sort}", got "${repSort}"`,
      );
    }
    return replacement;
  }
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

function substFormula(f: Formula, map: Substitution): Formula {
  switch (f.kind) {
    case "true":
    case "false":
      return f;
    case "pred": {
      let changed = false;
      const nextArgs = f.args.map((arg) => {
        const next = substTerm(arg, map);
        if (next !== arg) changed = true;
        return next;
      });
      return changed ? { kind: "pred", name: f.name, args: nextArgs } : f;
    }
    case "eq": {
      const left = substTerm(f.left, map);
      const right = substTerm(f.right, map);
      return left === f.left && right === f.right ? f : { kind: "eq", left, right };
    }
    case "not": {
      const arg = substFormula(f.arg, map);
      return arg === f.arg ? f : { kind: "not", arg };
    }
    case "forall":
    case "exists": {
      const free = freeVars(f.body);
      const relevant = new Map<string, Term>();
      const incoming = new Set<string>();
      for (const [id, replacement] of map) {
        if (id === f.var || !free.has(id)) continue;
        relevant.set(id, replacement);
        for (const mentioned of freeVars(replacement)) incoming.add(mentioned);
      }
      if (relevant.size === 0) return f;
      if (!incoming.has(f.var)) {
        const body = substFormula(f.body, relevant);
        return body === f.body
          ? f
          : f.label !== undefined
            ? { kind: f.kind, var: f.var, sort: f.sort, label: f.label, body }
            : { kind: f.kind, var: f.var, sort: f.sort, body };
      }
      const renamed = allocateVarId(new Set([...free, ...incoming, f.var]));
      const renamedVar: Var =
        f.label !== undefined
          ? { kind: "var", name: renamed, sort: f.sort, label: f.label }
          : { kind: "var", name: renamed, sort: f.sort };
      relevant.set(f.var, renamedVar);
      const body = substFormula(f.body, relevant);
      return f.label !== undefined
        ? { kind: f.kind, var: renamed, sort: f.sort, label: f.label, body }
        : { kind: f.kind, var: renamed, sort: f.sort, body };
    }
    default: {
      const left = substFormula(f.left, map);
      const right = substFormula(f.right, map);
      return left === f.left && right === f.right ? f : { kind: f.kind, left, right };
    }
  }
}

// ── Structural & Alpha Equality ─────────────────────────────────────────────

/** Structural equality: exact AST shape, including variable identifiers and sort annotations. */
export function equals(aInput: NodeInput, bInput: NodeInput): boolean {
  const a = toNode(aInput);
  const b = toNode(bInput);
  if (a === b) return true;
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "true":
    case "false":
      return true;
    case "var": {
      const other = b as typeof a;
      return a.name === other.name && a.sort === other.sort;
    }
    case "fn": {
      const other = b as typeof a;
      return (
        a.name === other.name &&
        a.sort === other.sort &&
        a.args.length === other.args.length &&
        a.args.every((arg, i) => equals(arg, other.args[i]!))
      );
    }
    case "pred": {
      const other = b as typeof a;
      return (
        a.name === other.name &&
        a.args.length === other.args.length &&
        a.args.every((arg, i) => equals(arg, other.args[i]!))
      );
    }
    case "eq": {
      const other = b as typeof a;
      return equals(a.left, other.left) && equals(a.right, other.right);
    }
    case "not":
      return equals(a.arg, (b as typeof a).arg);
    case "forall":
    case "exists": {
      const other = b as typeof a;
      return a.var === other.var && a.sort === other.sort && equals(a.body, other.body);
    }
    default: {
      const other = b as typeof a;
      return equals(a.left, other.left) && equals(a.right, other.right);
    }
  }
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
    if (t.kind === "fn") {
      const sortTag = t.sort !== undefined ? `:${q(t.sort)}` : "";
      return `${q(t.name)}${sortTag}(${t.args.map(termKey).join(",")})`;
    }
    const index = bound.lastIndexOf(t.name);
    return index === -1 ? `?${q(t.name)}:${q(t.sort)}` : `#${bound.length - 1 - index}`;
  };

  const formulaKey = (f: Formula): string => {
    switch (f.kind) {
      case "true":
        return "T";
      case "false":
        return "F";
      case "pred":
        return `P${q(f.name)}(${f.args.map(termKey).join(",")})`;
      case "eq":
        return `=(${termKey(f.left)},${termKey(f.right)})`;
      case "not":
        return `~(${formulaKey(f.arg)})`;
      case "forall":
      case "exists": {
        bound.push(f.var);
        const body = formulaKey(f.body);
        bound.pop();
        return `${f.kind === "forall" ? "A" : "E"}:${q(f.sort)}(${body})`;
      }
      default:
        return `${f.kind}(${formulaKey(f.left)},${formulaKey(f.right)})`;
    }
  };

  return isTerm(node) ? termKey(node) : formulaKey(node);
}

/** Equality up to bound-variable renaming (`∀x: S. P(x)` equals `∀y: S. P(y)`). */
export function alphaEquals(a: NodeInput, b: NodeInput): boolean {
  return key(a) === key(b);
}

// ── Signature & Sort Checking ───────────────────────────────────────────────

/**
 * Validates identifier legality, arities, and sort consistency across terms, predicates,
 * equalities, and quantifiers. Reports at most one diagnostic per `(code, symbol)` pair.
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

  const visitFormula = (f: Formula): void => {
    switch (f.kind) {
      case "true":
      case "false":
        return;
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
        return;
      }
      case "eq": {
        const leftSort = visitTerm(f.left);
        const rightSort = visitTerm(f.right);
        if (leftSort !== undefined && rightSort !== undefined && leftSort !== rightSort) {
          report("sort-mismatch", "=", `Equality compares sort "${leftSort}" with "${rightSort}"`);
        }
        return;
      }
      case "not":
        visitFormula(f.arg);
        return;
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
        visitFormula(f.body);
        boundStack.pop();
        return;
      }
      default:
        visitFormula(f.left);
        visitFormula(f.right);
    }
  };

  if (isTerm(node)) visitTerm(node);
  else visitFormula(node);
  return out;
}
