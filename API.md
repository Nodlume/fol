# @quokkaquery/fol — API Reference

Strongly typed many-sorted first-order logic with equality in TypeScript: plain-data JSON-serialisable AST, sort- and arity-checked builders, ASCII/Unicode/LaTeX/TPTP printers, capture-avoiding substitution, static signature/sort validation, and typed finite-model evaluation. Zero runtime dependencies and zero string parsing.

```ts
import {
  sort, constant, fn, predicate, signature, v,
  top, bottom, not, and, or, implies, iff, eq, neq, forall, exists,
  freeVars, freeVarTerms, isClosed, subst, substitute, equals, alphaEquals, key, check,
  print, tptpProblem,
  defineModel, assign, evaluate, queryAssignments, counterexamples,
} from "@quokkaquery/fol";
```

## AST & Signature Types (`types.ts`)

```ts
type Term = Var | Fn;
interface Var { readonly kind: "var"; readonly name: string; readonly sort: string; readonly label?: string }
interface Fn  { readonly kind: "fn";  readonly name: string; readonly args: readonly Term[]; readonly sort?: string }

type Formula = Truth | Pred | Eq | Not | Binary | Quantified;
interface Truth      { readonly kind: "true" | "false" }
interface Pred       { readonly kind: "pred"; readonly name: string; readonly args: readonly Term[] }
interface Eq         { readonly kind: "eq"; readonly left: Term; readonly right: Term }
interface Not        { readonly kind: "not"; readonly arg: Formula }
type Connective = "and" | "or" | "implies" | "iff";
interface Binary     { readonly kind: Connective; readonly left: Formula; readonly right: Formula }
type Quantifier = "forall" | "exists";
interface Quantified {
  readonly kind: Quantifier;
  readonly var: string;     // matches Var.name
  readonly sort: string;
  readonly label?: string;
  readonly body: Formula;
}
type Atom = Pred | Eq;

interface FnDecl { readonly args: readonly string[]; readonly ret: string }
interface Signature {
  readonly sorts: ReadonlySet<string>;
  readonly fns: ReadonlyMap<string, FnDecl>;         // constants have args: []
  readonly preds: ReadonlyMap<string, readonly string[]>;
}

type Substitution = ReadonlyMap<string, Term>;
type DiagnosticCode =
  | "unknown-symbol"
  | "unknown-sort"
  | "wrong-kind"
  | "arity-mismatch"
  | "sort-mismatch"
  | "invalid-name";

interface Diagnostic {
  readonly code: DiagnosticCode;
  readonly symbol: string;
  readonly message: string;
}
```

All AST nodes are readonly and JSON-serialisable. `neq(a, b)` constructs `not(eq(a, b))`.

## Sorts, Symbols & Formula Builders (`build.ts`)

```ts
interface Sort<out T = unknown> { readonly kind: "sort"; readonly name: string }
type InferSort<S> = S extends Sort<infer T> ? T : never;

interface Expr<out T = unknown> {
  readonly kind: "expr";
  readonly term: Term;
  readonly sort: Sort<T>;
}
interface VarExpr<out T = unknown> extends Expr<T> {
  readonly term: Var;
  readonly id: string;      // fresh unique ID ("v1", "v2", ...)
  readonly label: string;   // human display label
}
interface ConstSym<out T = unknown> extends Expr<T> {
  readonly term: Fn;
  readonly name: string;
}
interface FnSym<Args extends readonly unknown[] = readonly unknown[], Ret = unknown> {
  readonly kind: "fn-sym";
  readonly name: string;
  readonly arity: number;
  readonly argSorts: { readonly [I in keyof Args]: Sort<Args[I]> };
  readonly retSort: Sort<Ret>;
  (...args: ExprTuple<Args>): Expr<Ret>;
}
interface PredSym<Args extends readonly unknown[] = readonly unknown[]> {
  readonly kind: "pred-sym";
  readonly name: string;
  readonly arity: number;
  readonly argSorts: { readonly [I in keyof Args]: Sort<Args[I]> };
  (...args: ExprTuple<Args>): Pred;
}

function sort<T = unknown>(name: string): Sort<T>;
function v<T>(s: Sort<T>, label?: string): VarExpr<T>;
function constant<T>(name: string, s: Sort<T>): ConstSym<T>;
function fn<const ArgSorts extends readonly [Sort<any>, ...Sort<any>[]], RetSort extends Sort<any>>(
  name: string,
  argSorts: ArgSorts,
  retSort: RetSort,
): FnSym<DecodedSorts<ArgSorts>, InferSort<RetSort>>;
function predicate<const ArgSorts extends readonly Sort<any>[]>(
  name: string,
  ...argSorts: ArgSorts
): PredSym<DecodedSorts<ArgSorts>>;

interface SignatureSpec {
  readonly sorts?: readonly Sort<any>[];
  readonly consts?: readonly ConstSym<any>[];
  readonly fns?: readonly FnSym<any, any>[];
  readonly preds?: readonly PredSym<any>[];
}
function signature(spec?: SignatureSpec): Signature;

function isSort<T = unknown>(value: unknown): value is Sort<T>;
function isExpr<T = unknown>(value: unknown): value is Expr<T>;
function isVarExpr<T = unknown>(value: unknown): value is VarExpr<T>;

const top: Truth;
const bottom: Truth;
function not(arg: Formula): Not;
function and(...formulas: Formula[]): Formula;      // left fold; and() = top
function or(...formulas: Formula[]): Formula;       // left fold; or() = bottom
function implies(left: Formula, right: Formula): Binary;
function iff(left: Formula, right: Formula): Binary;

function eq<T>(left: Expr<T>, right: Expr<NoInfer<T>>): Eq;
function neq<T>(left: Expr<T>, right: Expr<NoInfer<T>>): Not;

type BinderSpec<T = any> = Sort<T> | readonly [Sort<T>, string];
function forall<T>(s: Sort<T>, body: (x: VarExpr<T>) => Formula): Formula;
function forall<T>(s: Sort<T>, label: string, body: (x: VarExpr<T>) => Formula): Formula;
function forall<const Binders extends readonly BinderSpec[]>(
  binders: Binders,
  body: (...vars: BinderVars<Binders>) => Formula,
): Formula;
function exists<T>(s: Sort<T>, body: (x: VarExpr<T>) => Formula): Formula;
function exists<T>(s: Sort<T>, label: string, body: (x: VarExpr<T>) => Formula): Formula;
function exists<const Binders extends readonly BinderSpec[]>(
  binders: Binders,
  body: (...vars: BinderVars<Binders>) => Formula,
): Formula;
```

- Every `v`, `forall`, and `exists` call allocates a fresh variable ID (`v1`, `v2`, ...), so nested binders with identical display labels never capture or shadow outer variables.
- Unlabeled binders in multi-variable `forall([S1, S2, ...], ...)` / `exists([S1, S2, ...], ...)` default to `'x'`, `'y'`, `'z'`, `'u'`, `'v'`, `'w'`, `'x1'`, `'x2'`, ...
- Wrong arities and mismatched argument or equality sorts fail at compile time (`tsc`) and throw `Error` / `TypeError` at runtime.

## Syntactic Operations (`ops.ts`)

```ts
type NodeInput = Formula | Term | Expr<any>;

function toNode(input: Expr<any>): Term;
function toNode<N extends Formula | Term>(input: N): N;
function isTerm(node: Formula | Term): node is Term;
function isTerm(node: NodeInput): node is Term | Expr<any>;

function freeVarTerms(node: NodeInput): Var[];      // first-occurrence order, deduplicated by Var.name
function freeVars(node: NodeInput): Set<string>;    // variable IDs in first-occurrence order
function isClosed(formula: Formula): boolean;

interface SubstPair<out T = unknown> {
  readonly variable: VarExpr<T>;
  readonly replacement: Expr<T>;
}
type SubstInput = readonly SubstPair[] | Substitution;

function subst<T>(variable: VarExpr<T>, replacement: Expr<NoInfer<T>>): SubstPair<T>;
function substitute<T>(node: Expr<T>, pairs: SubstInput): Expr<T>;
function substitute(node: Term, pairs: SubstInput): Term;
function substitute(node: Formula, pairs: SubstInput): Formula;

function equals(a: NodeInput, b: NodeInput): boolean;
function alphaEquals(a: NodeInput, b: NodeInput): boolean;
function key(node: NodeInput): string;              // canonical alpha-equivalence key (sort-aware)
function check(node: NodeInput, signature?: Signature): Diagnostic[];
```

- `key` and `alphaEquals` include quantifier sort names (`A:"Person"(...)` vs `A:"Nat"(...)`), keeping sentences over distinct sorts distinct.
- `check` validates identifier legality, binder/variable sort agreement, and same-sort equalities unconditionally; when given a `Signature`, it also checks declared sorts (`unknown-sort`), declared symbols (`unknown-symbol`), function/predicate kind (`wrong-kind`), arities (`arity-mismatch`), and argument/return sorts (`sort-mismatch`).

## Printing (`print.ts`)

```ts
type PrintStyle = "ascii" | "unicode" | "latex" | "tptp";
interface PrintOptions { readonly style?: PrintStyle }

function print(node: NodeInput, options?: PrintOptions): string;
function tptpProblem(problem: { axioms?: readonly Formula[]; conjecture?: Formula }): string;
```

- Variables render using `label ?? name`, automatically disambiguating distinct variable IDs that share a display label in overlapping scopes (`forall x x1. Likes(x, x1)`).
- Constants outside standard identifier/numeral syntax (such as URL paths `"/tools/calc"`) render as quoted literals across all styles.
- `tptp` emits fully parenthesised FOF with distinct uppercase variable names and single-quoted non-lowercase functors.

## Strongly Typed Finite-Model Evaluation (`evaluate.ts`)

```ts
interface ModelOptions {
  readonly herbrandConsts?: boolean; // default true: string constants in domain(sort) evaluate to their own name
  readonly closedWorld?: boolean;    // default false: uninterpreted predicates return false instead of throwing
}

class FiniteModel {
  domain<T>(s: Sort<T>, elements: readonly T[]): FiniteModel;
  const<T>(sym: ConstSym<T>, value: NoInfer<T>): FiniteModel;
  fn<Args extends readonly unknown[], Ret>(sym: FnSym<Args, Ret>, impl: (...args: Args) => Ret): FiniteModel;
  pred<Args extends readonly unknown[]>(sym: PredSym<Args>, impl: (...args: Args) => boolean): FiniteModel;
  hasSort(s: Sort<any>): boolean;
  getDomain<T>(s: Sort<T>): readonly T[];
}

function defineModel(options?: ModelOptions): FiniteModel;

interface VarBinding<out T = unknown> { readonly variable: VarExpr<T>; readonly value: T }
function assign<T>(variable: VarExpr<T>, value: NoInfer<T>): VarBinding<T>;

function evaluate(formula: Formula, model: FiniteModel, bindings?: readonly VarBinding[]): boolean;

type VarsTuple<Vars extends readonly VarExpr<any>[]> = {
  -readonly [I in keyof Vars]: Vars[I] extends VarExpr<infer T> ? T : never;
};
interface QueryAssignmentsResult<Row extends readonly unknown[]> {
  readonly rows: Row[];
  readonly total: number;
  readonly truncated: boolean;
}
function queryAssignments<const Vars extends readonly VarExpr<any>[]>(
  vars: Vars,
  formula: Formula,
  model: FiniteModel,
  options?: { limit?: number },
): QueryAssignmentsResult<VarsTuple<Vars>>;

interface CounterexampleResult {
  readonly holds: boolean;
  readonly checked: number;
  readonly violations: Record<string, unknown>[];
  readonly tuples: unknown[][];
  readonly truncated: boolean;
}
function counterexamples(
  sentence: Formula,
  model: FiniteModel,
  options?: { limit?: number },
): CounterexampleResult;
```

- `FiniteModel` is immutable: `.domain`, `.const`, `.fn`, and `.pred` return new `FiniteModel` instances, and domain membership is checked via `Object.is` (supporting numbers, literal unions, strings, booleans, and object references).

## Identifier Helpers (`names.ts`)

```ts
const RESERVED_WORDS: ReadonlySet<string>; // forall exists not and or implies iff true false
function isIdentifier(name: string): boolean;
function isNumeral(name: string): boolean;
function isConstantName(name: string): boolean;
function needsConstantQuotes(name: string): boolean;
function freshName(base: string, avoid: ReadonlySet<string>): string;
```
