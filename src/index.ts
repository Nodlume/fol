/**
 * Package entry point for first-order logic formulas. Re-exports the public
 * surface of each module: AST types, builders, printing, structural
 * operations, finite-model evaluation, and identifier helpers. Each export is
 * documented in the module it comes from.
 */

// Term, formula, signature, substitution and diagnostic types.
export type {
  Atom,
  Binary,
  Connective,
  Diagnostic,
  DiagnosticCode,
  DiagnosticPath,
  Eq,
  Fn,
  FnDecl,
  FnSignature,
  Formula,
  Not,
  Pred,
  Quantified,
  Quantifier,
  Signature,
  Substitution,
  Term,
  Truth,
  Var,
} from "./types.js";

// Builders for sorts, signatures, symbols, variables and connectives, plus the
// type-level helpers that carry sort information through them.
export {
  and,
  bottom,
  constant,
  eq,
  exists,
  fn,
  forall,
  iff,
  implies,
  isExpr,
  isSort,
  isVarExpr,
  neq,
  not,
  or,
  predicate,
  signature,
  sort,
  top,
  v,
} from "./build.js";
export type {
  BinderEntry,
  BinderSpec,
  BinderVars,
  ConstSym,
  DecodedSorts,
  Expr,
  ExprTuple,
  FnSym,
  InferSort,
  PredSym,
  SignatureSpec,
  Sort,
  SortsTuple,
  VarExpr,
} from "./build.js";

// Text rendering in selectable styles, and TPTP problem output.
export { print, tptpProblem } from "./print.js";
export type { PrintOptions, PrintStyle, TptpProblem } from "./print.js";

// Structural operations: equality (plain and alpha), free variables,
// substitution, checking, and keys.
export {
  alphaEquals,
  check,
  equals,
  freeVarTerms,
  freeVars,
  isClosed,
  isTerm,
  key,
  subst,
  substitute,
  toNode,
} from "./ops.js";
export type { NodeInput, SubstInput, SubstPair } from "./ops.js";

// Evaluation against finite models (callback predicates or indexed tuple
// relations), counterexample search, assignment queries, and step/time budgets.
export {
  BudgetExceededError,
  FiniteModel,
  assign,
  counterexamples,
  defineModel,
  evaluate,
  queryAssignments,
} from "./evaluate.js";
export type {
  BudgetOptions,
  CounterexampleOptions,
  CounterexampleResult,
  ModelOptions,
  QueryAssignmentsOptions,
  QueryAssignmentsResult,
  VarBinding,
  VarsTuple,
} from "./evaluate.js";

// Safe decoding of formulas from untyped data such as parsed JSON.
export { decodeFormula } from "./decode.js";
export type { DecodeOptions, DecodeResult } from "./decode.js";

// Identifier and constant-name validation, reserved words, and fresh-name generation.
export { RESERVED_WORDS, freshName, isConstantName, isIdentifier, isNumeral, needsConstantQuotes } from "./names.js";
