/**
 * Typed construction API for many-sorted first-order formulas.
 *
 * Sort, symbol, and variable handles carry a phantom TypeScript domain type so that
 * mismatched sorts can be rejected by the compiler; the term, atom, and equality
 * constructors also compare sort names at run time before emitting the plain
 * `Term` / `Formula` AST from `types.ts`.
 */
import { freshName, isConstantName, isIdentifier } from "./names.js";
import type { Binary, Eq, Fn, FnDecl, Formula, Not, Pred, Quantifier, Signature, Term, Truth, Var } from "./types.js";

// ── Sorts & Typed Expressions ───────────────────────────────────────────────

declare const SORT_TYPE: unique symbol;
declare const EXPR_TYPE: unique symbol;

/** A named first-order sort carrying phantom TypeScript domain type `T`. */
export interface Sort<out T = unknown> {
  readonly kind: "sort";
  readonly name: string;
  readonly [SORT_TYPE]?: () => T;
}

/** Extracts the TypeScript domain type `T` carried by a `Sort<T>`. */
export type InferSort<S> = S extends Sort<infer T> ? T : never;

/** Declare a named sort `Sort<T>`. `name` must be a valid identifier. */
export function sort<T = unknown>(name: string): Sort<T> {
  assertIdentifier(name, "sort");
  return Object.freeze({ kind: "sort" as const, name });
}

/** Runtime type guard for `Sort<T>`. */
export function isSort<T = unknown>(value: unknown): value is Sort<T> {
  return (
    typeof value === "object" &&
    value !== null &&
    (value as { kind?: unknown }).kind === "sort" &&
    typeof (value as { name?: unknown }).name === "string"
  );
}

/** A typed term expression carrying an AST `Term` and its `Sort<T>`. */
export interface Expr<out T = unknown> {
  readonly kind: "expr";
  readonly term: Term;
  readonly sort: Sort<T>;
  readonly [EXPR_TYPE]?: () => T;
}

/** A typed logic variable handle extending `Expr<T>` with a unique `id` and display `label`. */
export interface VarExpr<out T = unknown> extends Expr<T> {
  readonly term: Var;
  /** Unique variable identifier (`v1`, `v2`, ...) preventing accidental shadowing. */
  readonly id: string;
  /** Human-readable variable label (`x`, `y`, ...) rendered by `print`. */
  readonly label: string;
}

/** Runtime type guard for `Expr<T>`. */
export function isExpr<T = unknown>(value: unknown): value is Expr<T> {
  return (
    typeof value === "object" &&
    value !== null &&
    (value as { kind?: unknown }).kind === "expr" &&
    "term" in value &&
    "sort" in value
  );
}

/** Runtime type guard for `VarExpr<T>`. */
export function isVarExpr<T = unknown>(value: unknown): value is VarExpr<T> {
  return isExpr<T>(value) && value.term.kind === "var" && "id" in value && "label" in value;
}

let varCounter = 0;

/** Allocates a fresh unique variable identifier (`v1`, `v2`, ...) avoiding any IDs in `avoid`. */
export function allocateVarId(avoid?: ReadonlySet<string>): string {
  for (;;) {
    const candidate = `v${++varCounter}`;
    if (!avoid?.has(candidate)) return candidate;
  }
}

/**
 * Allocate a fresh typed logic variable of sort `s`.
 *
 * Every call mints a distinct variable identity (`v1`, `v2`, ...), so separate `v(...)`
 * calls or nested quantifiers with identical display labels never collide or shadow.
 */
export function v<T>(s: Sort<T>, label?: string): VarExpr<T> {
  assertSort(s, "v");
  if (label !== undefined) assertIdentifier(label, "variable");
  const id = allocateVarId();
  const display = label ?? id;
  const term: Var = { kind: "var", name: id, sort: s.name, label: display };
  return { kind: "expr", term, sort: s, id, label: display };
}

// ── Constants, Functions & Predicates ───────────────────────────────────────

/** A 0-ary constant symbol handle usable directly as an `Expr<T>`. */
export interface ConstSym<out T = unknown> extends Expr<T> {
  readonly term: Fn;
  readonly name: string;
}

/** Declare a sorted constant symbol `c : s`. Numerals and quoted constant names are allowed. */
export function constant<T>(name: string, s: Sort<T>): ConstSym<T> {
  if (!isConstantName(name)) throw new Error(`"${name}" is not a valid constant name`);
  assertSort(s, `constant "${name}"`);
  const term: Fn = { kind: "fn", name, args: [], sort: s.name };
  return { kind: "expr", name, sort: s, term };
}

/** Maps a tuple of `Sort` handles to the corresponding tuple of TypeScript value types. */
export type DecodedSorts<Sorts extends readonly Sort<any>[]> = {
  -readonly [I in keyof Sorts]: InferSort<Sorts[I]>;
};

/** Maps a tuple of TypeScript value types to a tuple of typed `Expr` parameters. */
export type ExprTuple<Args extends readonly unknown[]> = {
  -readonly [I in keyof Args]: Expr<Args[I]>;
};

/** Maps a tuple of TypeScript value types to a readonly tuple of `Sort` handles. */
export type SortsTuple<Args extends readonly unknown[]> = {
  readonly [I in keyof Args]: Sort<Args[I]>;
};

/** A first-class sorted function symbol (`arity >= 1`), callable to construct compound `Expr<Ret>` terms. */
export interface FnSym<Args extends readonly unknown[] = readonly unknown[], Ret = unknown> {
  readonly kind: "fn-sym";
  readonly name: string;
  readonly arity: number;
  readonly argSorts: SortsTuple<Args>;
  readonly retSort: Sort<Ret>;
  (...args: ExprTuple<Args>): Expr<Ret>;
}

/** Declare a sorted function symbol `f : (s1, ..., sn) -> retSort` (`n >= 1`). */
export function fn<
  const ArgSorts extends readonly [Sort<any>, ...Sort<any>[]],
  RetSort extends Sort<any>,
>(
  name: string,
  argSorts: ArgSorts,
  retSort: RetSort,
): FnSym<DecodedSorts<ArgSorts>, InferSort<RetSort>> {
  assertIdentifier(name, "function");
  if (!Array.isArray(argSorts) || argSorts.length === 0) {
    throw new Error(`function "${name}" requires at least 1 argument sort; use constant() for 0-ary constants`);
  }
  for (const s of argSorts) assertSort(s, `function "${name}"`);
  assertSort(retSort, `function "${name}"`);

  type Args = DecodedSorts<ArgSorts>;
  type Ret = InferSort<RetSort>;
  const frozenArgSorts = Object.freeze([...argSorts]) as unknown as SortsTuple<Args>;
  const arity = frozenArgSorts.length;

  const apply = (...args: ExprTuple<Args>): Expr<Ret> => {
    if (args.length !== arity) {
      throw new Error(`"${name}" takes ${arity} argument${arity === 1 ? "" : "s"}, got ${args.length}`);
    }
    const termArgs: Term[] = new Array(arity);
    for (let i = 0; i < arity; i++) {
      const arg = args[i];
      const expected = frozenArgSorts[i]!;
      if (!isExpr(arg)) {
        throw new TypeError(`argument ${i + 1} of "${name}" must be a typed Expr`);
      }
      if (arg.sort.name !== expected.name) {
        throw new TypeError(
          `sort mismatch in argument ${i + 1} of "${name}": expected "${expected.name}", got "${arg.sort.name}"`,
        );
      }
      termArgs[i] = arg.term;
    }
    return {
      kind: "expr",
      sort: retSort as unknown as Sort<Ret>,
      term: { kind: "fn", name, args: termArgs, sort: retSort.name },
    };
  };

  Object.defineProperty(apply, "name", { value: name, configurable: true });
  return Object.assign(apply, {
    kind: "fn-sym" as const,
    arity,
    argSorts: frozenArgSorts,
    retSort: retSort as unknown as Sort<Ret>,
  }) as FnSym<Args, Ret>;
}

/** A first-class sorted predicate symbol (`arity >= 0`), callable to construct `Pred` atoms. */
export interface PredSym<Args extends readonly unknown[] = readonly unknown[]> {
  readonly kind: "pred-sym";
  readonly name: string;
  readonly arity: number;
  readonly argSorts: SortsTuple<Args>;
  (...args: ExprTuple<Args>): Pred;
}

/** Declare a sorted predicate symbol `P(s1, ..., sn)`. Omit `argSorts` for a 0-ary propositional atom. */
export function predicate<const ArgSorts extends readonly Sort<any>[]>(
  name: string,
  ...argSorts: ArgSorts
): PredSym<DecodedSorts<ArgSorts>> {
  assertIdentifier(name, "predicate");
  for (const s of argSorts) assertSort(s, `predicate "${name}"`);

  type Args = DecodedSorts<ArgSorts>;
  const frozenArgSorts = Object.freeze([...argSorts]) as unknown as SortsTuple<Args>;
  const arity = frozenArgSorts.length;

  const apply = (...args: ExprTuple<Args>): Pred => {
    if (args.length !== arity) {
      throw new Error(`"${name}" takes ${arity} argument${arity === 1 ? "" : "s"}, got ${args.length}`);
    }
    const termArgs: Term[] = new Array(arity);
    for (let i = 0; i < arity; i++) {
      const arg = args[i];
      const expected = frozenArgSorts[i]!;
      if (!isExpr(arg)) {
        throw new TypeError(`argument ${i + 1} of "${name}" must be a typed Expr`);
      }
      if (arg.sort.name !== expected.name) {
        throw new TypeError(
          `sort mismatch in argument ${i + 1} of "${name}": expected "${expected.name}", got "${arg.sort.name}"`,
        );
      }
      termArgs[i] = arg.term;
    }
    return { kind: "pred", name, args: termArgs };
  };

  Object.defineProperty(apply, "name", { value: name, configurable: true });
  return Object.assign(apply, {
    kind: "pred-sym" as const,
    arity,
    argSorts: frozenArgSorts,
  }) as PredSym<Args>;
}

function freezeReadonlySet<T>(source: Set<T>): ReadonlySet<T> {
  const view: ReadonlySet<T> = {
    get size() {
      return source.size;
    },
    has: (value: T) => source.has(value),
    forEach: (cb, thisArg) => {
      for (const item of source) cb.call(thisArg, item, item, view);
    },
    entries: () => source.entries(),
    keys: () => source.keys(),
    values: () => source.values(),
    [Symbol.iterator]: () => source[Symbol.iterator](),
  };
  return Object.freeze(view);
}

function freezeReadonlyMap<K, V>(source: Map<K, V>): ReadonlyMap<K, V> {
  const view: ReadonlyMap<K, V> = {
    get size() {
      return source.size;
    },
    get: (key: K) => source.get(key),
    has: (key: K) => source.has(key),
    forEach: (cb, thisArg) => {
      for (const [k, v] of source) cb.call(thisArg, v, k, view);
    },
    entries: () => source.entries(),
    keys: () => source.keys(),
    values: () => source.values(),
    [Symbol.iterator]: () => source[Symbol.iterator](),
  };
  return Object.freeze(view);
}

// ── Signatures ──────────────────────────────────────────────────────────────

/** Symbol handles accepted by `signature()` to assemble a many-sorted `Signature`. */
export interface SignatureSpec {
  readonly sorts?: readonly Sort<any>[];
  readonly consts?: readonly ConstSym<any>[];
  readonly fns?: readonly FnSym<any, any>[];
  readonly preds?: readonly PredSym<any>[];
}

/**
 * Assemble a sorted `Signature` from `Sort`, `ConstSym`, `FnSym`, and `PredSym` handles.
 *
 * Sorts referenced by declared constants, functions, and predicates are included automatically
 * alongside any standalone sorts listed in `spec.sorts`. Throws if any constant, function, or
 * predicate name is declared twice (they share one namespace), if a name is not a valid
 * identifier / constant name, if a function handle has no argument sorts, or if a sort entry
 * is not a `Sort` handle.
 */
export function signature(spec: SignatureSpec = {}): Signature {
  const sorts = new Set<string>();
  const fns = new Map<string, FnDecl>();
  const preds = new Map<string, readonly string[]>();

  const registerSort = (s: Sort<any>): string => {
    assertSort(s, "signature");
    assertIdentifier(s.name, "sort");
    sorts.add(s.name);
    return s.name;
  };

  const ensureUniqueSymbol = (name: string): void => {
    if (fns.has(name) || preds.has(name)) {
      throw new Error(`"${name}" is declared more than once`);
    }
  };

  for (const s of spec.sorts ?? []) registerSort(s);

  for (const c of spec.consts ?? []) {
    if (!isConstantName(c.name)) throw new Error(`"${c.name}" is not a valid constant name`);
    ensureUniqueSymbol(c.name);
    const ret = registerSort(c.sort);
    fns.set(c.name, Object.freeze({ args: Object.freeze([] as string[]), ret }));
  }

  for (const f of spec.fns ?? []) {
    assertIdentifier(f.name, "function");
    if (!Array.isArray(f.argSorts) || f.argSorts.length === 0) {
      throw new Error(`function "${f.name}" has invalid arity 0`);
    }
    ensureUniqueSymbol(f.name);
    const args = Object.freeze(f.argSorts.map(registerSort));
    const ret = registerSort(f.retSort);
    fns.set(f.name, Object.freeze({ args, ret }));
  }

  for (const p of spec.preds ?? []) {
    assertIdentifier(p.name, "predicate");
    ensureUniqueSymbol(p.name);
    const args = Object.freeze(p.argSorts.map(registerSort));
    preds.set(p.name, args);
  }

  return Object.freeze({
    sorts: freezeReadonlySet(sorts),
    fns: freezeReadonlyMap(fns),
    preds: freezeReadonlyMap(preds),
  });
}

// ── Connectives & Same-Sort Equality ────────────────────────────────────────

/** The constant true formula; also the result of an empty `and()`. */
export const top: Truth = Object.freeze({ kind: "true" });
/** The constant false formula; also the result of an empty `or()`. */
export const bottom: Truth = Object.freeze({ kind: "false" });

/** Negation `¬arg`. Formulas are untyped, so no sort checking happens here. */
export const not = (arg: Formula): Not => ({ kind: "not", arg });
/** Implication `left → right`; operand order is significant. */
export const implies = (left: Formula, right: Formula): Binary => ({ kind: "implies", left, right });
/** Biconditional `left ↔ right`. */
export const iff = (left: Formula, right: Formula): Binary => ({ kind: "iff", left, right });

/** Conjunction folded to the left. `and()` is `top`; `and(a)` is `a`. */
export function and(...formulas: Formula[]): Formula {
  if (formulas.length === 0) return top;
  return formulas.reduce((left, right) => ({ kind: "and", left, right }));
}

/** Disjunction folded to the left. `or()` is `bottom`; `or(a)` is `a`. */
export function or(...formulas: Formula[]): Formula {
  if (formulas.length === 0) return bottom;
  return formulas.reduce((left, right) => ({ kind: "or", left, right }));
}

/**
 * Same-sort equality `left = right`. Throws a `TypeError` if either argument is not an `Expr` or
 * the sort names differ; the compiler also rejects the call when the two sorts carry distinct
 * domain types (sorts sharing a domain type, e.g. two `Sort<unknown>`, are only caught at run time).
 */
export function eq<T>(left: Expr<T>, right: Expr<NoInfer<T>>): Eq {
  if (!isExpr(left) || !isExpr(right)) {
    throw new TypeError("eq expects two typed Expr arguments");
  }
  if (left.sort.name !== right.sort.name) {
    throw new TypeError(`sort mismatch in "=": cannot compare "${left.sort.name}" with "${right.sort.name}"`);
  }
  return { kind: "eq", left: left.term, right: right.term };
}

/** Same-sort disequality `left != right`, represented as `not(eq(left, right))`. */
export function neq<T>(left: Expr<T>, right: Expr<NoInfer<T>>): Not {
  return not(eq(left, right));
}

// ── Multi-Sorted Quantifiers ────────────────────────────────────────────────

/** A binder specification in multi-variable `forall` / `exists`: either `Sort` or `[Sort, label]`. */
export type BinderSpec<T = any> = Sort<T> | readonly [Sort<T>, string];

/** Alias for `BinderSpec`. */
export type BinderEntry = BinderSpec;

type BinderSort<B> = B extends readonly [infer S extends Sort<any>, string]
  ? S
  : B extends Sort<any>
    ? B
    : never;

/** Maps a tuple of `BinderSpec` items to the corresponding tuple of bound `VarExpr` handles. */
export type BinderVars<Binders extends readonly BinderSpec[]> = {
  -readonly [I in keyof Binders]: VarExpr<InferSort<BinderSort<Binders[I]>>>;
};

const DEFAULT_BINDER_LABELS = ["x", "y", "z", "u", "v", "w"] as const;

function isLabeledBinder(entry: BinderSpec): entry is readonly [Sort<any>, string] {
  return Array.isArray(entry);
}

function nextDefaultLabel(index: number, used: Set<string>): string {
  for (let i = index; i < DEFAULT_BINDER_LABELS.length; i++) {
    const candidate = DEFAULT_BINDER_LABELS[i]!;
    if (!used.has(candidate)) return candidate;
  }
  for (let i = 0; i < DEFAULT_BINDER_LABELS.length; i++) {
    const candidate = DEFAULT_BINDER_LABELS[i]!;
    if (!used.has(candidate)) return candidate;
  }
  return freshName("x", used);
}

function quantify(
  kind: Quantifier,
  first: Sort<any> | readonly BinderSpec[],
  second: string | ((...vars: any[]) => Formula),
  third?: (x: any) => Formula,
): Formula {
  if (Array.isArray(first)) {
    const binders = first as readonly BinderSpec[];
    const body = second as (...vars: VarExpr<unknown>[]) => Formula;
    if (binders.length === 0) throw new Error(`${kind} requires at least one variable`);

    const usedLabels = new Set<string>();
    const rawEntries: Array<{ sort: Sort<unknown>; label?: string }> = binders.map((entry) => {
      if (isLabeledBinder(entry)) {
        if (entry.length !== 2) throw new TypeError(`Invalid binder tuple in ${kind}`);
        const [s, label] = entry;
        assertSort(s, kind);
        assertIdentifier(label, "variable");
        usedLabels.add(label);
        return { sort: s, label };
      }
      assertSort(entry, kind);
      return { sort: entry };
    });

    let unlabeledIdx = 0;
    const vars = rawEntries.map((item) => {
      if (item.label !== undefined) return v(item.sort, item.label);
      const label = nextDefaultLabel(unlabeledIdx++, usedLabels);
      usedLabels.add(label);
      return v(item.sort, label);
    });

    const inner = body(...vars);
    return vars.reduceRight<Formula>(
      (acc, variable) => ({
        kind,
        var: variable.id,
        sort: variable.sort.name,
        label: variable.label,
        body: acc,
      }),
      inner,
    );
  }

  const s = first as Sort<unknown>;
  assertSort(s, kind);
  const [label, body] =
    typeof second === "string" ? [second, third!] : ["x", second as (x: VarExpr<unknown>) => Formula];
  const variable = v(s, label);
  return {
    kind,
    var: variable.id,
    sort: s.name,
    label: variable.label,
    body: body(variable),
  };
}

/**
 * Universal quantification over one or more sorted variables.
 *
 * The single-sort form labels its variable `x` unless a label is given. The binder-array form
 * nests one quantifier per binder with the first binder outermost, gives unlabeled binders
 * default labels from `DEFAULT_BINDER_LABELS` that avoid explicit labels in the same array,
 * and throws on an empty array.
 */
export function forall<T>(s: Sort<T>, body: (x: VarExpr<T>) => Formula): Formula;
export function forall<T>(s: Sort<T>, label: string, body: (x: VarExpr<T>) => Formula): Formula;
export function forall<const Binders extends readonly BinderSpec[]>(
  binders: Binders,
  body: (...vars: BinderVars<Binders>) => Formula,
): Formula;
export function forall(
  first: Sort<any> | readonly BinderSpec[],
  second: string | ((...vars: any[]) => Formula),
  third?: (x: any) => Formula,
): Formula {
  return quantify("forall", first, second, third);
}

/**
 * Existential quantification over one or more sorted variables.
 *
 * Accepts the same overloads, default labels, and binder nesting order as `forall`.
 */
export function exists<T>(s: Sort<T>, body: (x: VarExpr<T>) => Formula): Formula;
export function exists<T>(s: Sort<T>, label: string, body: (x: VarExpr<T>) => Formula): Formula;
export function exists<const Binders extends readonly BinderSpec[]>(
  binders: Binders,
  body: (...vars: BinderVars<Binders>) => Formula,
): Formula;
export function exists(
  first: Sort<any> | readonly BinderSpec[],
  second: string | ((...vars: any[]) => Formula),
  third?: (x: any) => Formula,
): Formula {
  return quantify("exists", first, second, third);
}

// ── Validation Helpers ──────────────────────────────────────────────────────

function assertIdentifier(name: string, what: string): void {
  if (!isIdentifier(name)) throw new Error(`"${name}" is not a valid ${what} name`);
}

function assertSort(value: unknown, context: string): asserts value is Sort<unknown> {
  if (!isSort(value)) throw new TypeError(`${context} expected a Sort handle`);
}
