// ── Terms ───────────────────────────────────────────────────────────────────

/**
 * A sorted logic variable.
 *
 * `name` is a unique variable identifier (such as `"v1"`) for capture-free identity,
 * `sort` is the declared sort name, and `label` is the human-readable display name (such as `"x"`).
 */
export interface Var {
  readonly kind: "var";
  readonly name: string;
  readonly sort: string;
  readonly label?: string;
}

/** A function application. A constant is a function symbol with `args: []`. */
export interface Fn {
  readonly kind: "fn";
  readonly name: string;
  readonly args: readonly Term[];
  readonly sort?: string;
}

export type Term = Var | Fn;

// ── Formulas ────────────────────────────────────────────────────────────────

export interface Truth {
  readonly kind: "true" | "false";
}

/** A predicate applied to terms. A propositional atom is a predicate with `args: []`. */
export interface Pred {
  readonly kind: "pred";
  readonly name: string;
  readonly args: readonly Term[];
}

/** Same-sort equality between two terms. `a != b` is represented as `not(eq(a, b))`. */
export interface Eq {
  readonly kind: "eq";
  readonly left: Term;
  readonly right: Term;
}

export interface Not {
  readonly kind: "not";
  readonly arg: Formula;
}

export type Connective = "and" | "or" | "implies" | "iff";

export interface Binary {
  readonly kind: Connective;
  readonly left: Formula;
  readonly right: Formula;
}

export type Quantifier = "forall" | "exists";

/** A quantifier binding a single sorted variable (`var` matches `Var.name` in `body`). */
export interface Quantified {
  readonly kind: Quantifier;
  readonly var: string;
  readonly sort: string;
  readonly label?: string;
  readonly body: Formula;
}

export type Atom = Pred | Eq;
export type Formula = Truth | Atom | Not | Binary | Quantified;

// ── Signatures ──────────────────────────────────────────────────────────────

/** Sort declaration of a function or constant symbol (`args: []` for constants). */
export interface FnDecl {
  readonly args: readonly string[];
  readonly ret: string;
}

/** Alias for `FnDecl`. */
export type FnSignature = FnDecl;

/** Many-sorted signature declaring sorts, constants/functions, and predicates. */
export interface Signature {
  /** Declared sort names. */
  readonly sorts: ReadonlySet<string>;
  /** Function and constant symbols mapped to argument sorts and return sort. Constants have `args: []`. */
  readonly fns: ReadonlyMap<string, FnDecl>;
  /** Predicate symbols mapped to argument sorts. Propositional atoms have `[]`. */
  readonly preds: ReadonlyMap<string, readonly string[]>;
}

// ── Substitutions and diagnostics ───────────────────────────────────────────

/** Maps variable IDs (`Var.name`) to replacement terms. */
export type Substitution = ReadonlyMap<string, Term>;

export type DiagnosticCode =
  | "unknown-symbol"
  | "unknown-sort"
  | "wrong-kind"
  | "arity-mismatch"
  | "sort-mismatch"
  | "invalid-name";

/** A static validation problem reported by `check()`. */
export interface Diagnostic {
  readonly code: DiagnosticCode;
  /** The symbol, sort, or variable identifier the diagnostic refers to. */
  readonly symbol: string;
  readonly message: string;
}
