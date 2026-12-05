import { freshName, needsConstantQuotes } from "./names.js";
import { freeVarTerms, isTerm, toNode } from "./ops.js";
import type { NodeInput } from "./ops.js";
import type { Connective, Formula, Quantified, Quantifier, Term } from "./types.js";

export type PrintStyle = "ascii" | "unicode" | "latex" | "tptp";

export interface PrintOptions {
  /** Output style. Defaults to `"ascii"`. */
  readonly style?: PrintStyle;
}

/**
 * Renders a formula, term, or typed `Expr` with minimal parentheses and automatic
 * scope-aware variable label disambiguation (`x`, `x1`, `x2`, ...) when distinct
 * variables in scope share the same display label.
 */
export function print(input: NodeInput, options: PrintOptions = {}): string {
  const node = toNode(input);
  const style = options.style ?? "ascii";
  if (style === "tptp") {
    const names = tptpVariables(node);
    return isTerm(node) ? tptpTerm(node, names) : tptpFormula(node, names);
  }
  const symbols = SYMBOLS[style];
  const constants = collectConstantNames(node);
  const scope = createRootScope(node, constants);
  return isTerm(node) ? renderTerm(node, symbols, scope) : renderFormula(node, 0, true, symbols, scope, constants);
}

export interface TptpProblem {
  readonly axioms?: readonly Formula[];
  readonly conjecture?: Formula;
}

/** Renders a TPTP FOF problem file for external theorem provers such as Vampire or E. */
export function tptpProblem(problem: TptpProblem): string {
  const lines = (problem.axioms ?? []).map((axiom, i) => `fof(a${i + 1}, axiom, ${print(axiom, { style: "tptp" })}).`);
  if (problem.conjecture) lines.push(`fof(goal, conjecture, ${print(problem.conjecture, { style: "tptp" })}).`);
  return lines.join("\n") + "\n";
}

// ── Scope & Variable Disambiguation ─────────────────────────────────────────

interface PrintScope {
  readonly varNames: ReadonlyMap<string, string>;
  readonly usedDisplay: ReadonlySet<string>;
}

function collectConstantNames(node: Formula | Term): ReadonlySet<string> {
  const out = new Set<string>();
  const visitTerm = (t: Term): void => {
    if (t.kind === "fn") {
      if (t.args.length === 0) out.add(t.name);
      else for (const arg of t.args) visitTerm(arg);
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
        visitFormula(f.body);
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

function collectFreeLabels(node: Formula | Term): ReadonlySet<string> {
  const labels = new Set<string>();
  for (const v of freeVarTerms(node)) {
    labels.add(v.label ?? v.name);
  }
  return labels;
}

function createRootScope(node: Formula | Term, constants: ReadonlySet<string>): PrintScope {
  const varNames = new Map<string, string>();
  const usedDisplay = new Set<string>();
  const freeVarsList = freeVarTerms(node);
  const allRequestedFreeLabels = collectFreeLabels(node);

  for (const v of freeVarsList) {
    const base = v.label ?? v.name;
    const display = !usedDisplay.has(base)
      ? base
      : freshName(base, new Set([...usedDisplay, ...allRequestedFreeLabels, ...constants]));
    usedDisplay.add(display);
    varNames.set(v.name, display);
  }
  return { varNames, usedDisplay };
}

function bindQuantifierBlock(
  f: Quantified,
  scope: PrintScope,
  constants: ReadonlySet<string>,
): { readonly displayVars: string[]; readonly body: Formula; readonly nextScope: PrintScope } {
  const varNames = new Map(scope.varNames);
  const usedDisplay = new Set(scope.usedDisplay);
  const blockIds = new Set<string>();
  const displayVars: string[] = [];

  let current: Formula = f;
  while (current.kind === f.kind && !blockIds.has(current.var)) {
    blockIds.add(current.var);
    const existingForSameId = varNames.get(current.var);
    let display: string;
    if (existingForSameId !== undefined) {
      display = existingForSameId;
    } else {
      const base = current.label ?? current.var;
      display = !usedDisplay.has(base) ? base : freshName(base, new Set([...usedDisplay, ...constants]));
      usedDisplay.add(display);
      varNames.set(current.var, display);
    }
    displayVars.push(display);
    current = current.body;
  }

  return { displayVars, body: current, nextScope: { varNames, usedDisplay } };
}

// ── ASCII / Unicode / LaTeX ─────────────────────────────────────────────────

interface Symbols {
  readonly true: string;
  readonly false: string;
  readonly not: string;
  readonly eq: string;
  readonly neq: string;
  readonly binary: Readonly<Record<Connective, string>>;
  readonly quantifier: Readonly<Record<Quantifier, string>>;
  /** Separates variables within one quantifier block. */
  readonly varSeparator: string;
  /** Separates the variable block from the body. */
  readonly dot: string;
  readonly name: (name: string) => string;
}

const plain = (name: string): string => name;

const SYMBOLS: Readonly<Record<Exclude<PrintStyle, "tptp">, Symbols>> = {
  ascii: {
    true: "true",
    false: "false",
    not: "~",
    eq: " = ",
    neq: " != ",
    binary: { and: " & ", or: " | ", implies: " -> ", iff: " <-> " },
    quantifier: { forall: "forall ", exists: "exists " },
    varSeparator: " ",
    dot: ". ",
    name: plain,
  },
  unicode: {
    true: "⊤",
    false: "⊥",
    not: "¬",
    eq: " = ",
    neq: " ≠ ",
    binary: { and: " ∧ ", or: " ∨ ", implies: " → ", iff: " ↔ " },
    quantifier: { forall: "∀", exists: "∃" },
    varSeparator: " ",
    dot: ". ",
    name: plain,
  },
  latex: {
    true: "\\top",
    false: "\\bot",
    not: "\\lnot ",
    eq: " = ",
    neq: " \\neq ",
    binary: { and: " \\land ", or: " \\lor ", implies: " \\rightarrow ", iff: " \\leftrightarrow " },
    quantifier: { forall: "\\forall ", exists: "\\exists " },
    varSeparator: "\\, ",
    dot: ".\\, ",
    name: latexName,
  },
};

/** `x`, `x1`, `x'` stay math italics (with subscript); multi-letter names become `\mathit{...}`. */
function latexName(name: string): string {
  const short = /^([A-Za-z])([0-9]*)('*)$/.exec(name);
  if (short) return short[1]! + (short[2] ? `_{${short[2]}}` : "") + short[3]!;
  if (/^[0-9]+$/.test(name)) return name;
  return `\\mathit{${name.replace(/_/g, "\\_")}}`;
}

function latexQuotedConstant(name: string): string {
  const escaped = name
    .replace(/\\/g, "\\textbackslash{}")
    .replace(/([#$%&_{}])/g, "\\$1")
    .replace(/~/g, "\\textasciitilde{}")
    .replace(/\^/g, "\\textasciicircum{}");
  return `\\text{\\texttt{"${escaped}"}}`;
}

const PRECEDENCE: Readonly<Record<Connective, number>> = { iff: 1, implies: 2, or: 3, and: 4 };
const UNARY = 5;

function renderTerm(t: Term, s: Symbols, scope: PrintScope): string {
  if (t.kind === "var") {
    const display = scope.varNames.get(t.name) ?? t.label ?? t.name;
    return s.name(display);
  }
  if (t.args.length === 0) {
    if (needsConstantQuotes(t.name)) {
      return s.name === latexName ? latexQuotedConstant(t.name) : JSON.stringify(t.name);
    }
    return s.name(t.name);
  }
  return `${s.name(t.name)}(${t.args.map((arg) => renderTerm(arg, s, scope)).join(", ")})`;
}

/**
 * `min` is the loosest precedence allowed without parentheses. `open` indicates nothing follows
 * this subformula before the enclosing group closes, allowing an unparenthesised quantifier.
 */
function renderFormula(
  f: Formula,
  min: number,
  open: boolean,
  s: Symbols,
  scope: PrintScope,
  constants: ReadonlySet<string>,
): string {
  switch (f.kind) {
    case "true":
      return s.true;
    case "false":
      return s.false;
    case "pred":
      return f.args.length === 0
        ? s.name(f.name)
        : `${s.name(f.name)}(${f.args.map((arg) => renderTerm(arg, s, scope)).join(", ")})`;
    case "eq":
      return renderTerm(f.left, s, scope) + s.eq + renderTerm(f.right, s, scope);
    case "not":
      if (f.arg.kind === "eq") return renderTerm(f.arg.left, s, scope) + s.neq + renderTerm(f.arg.right, s, scope);
      if (f.arg.kind === "not" && f.arg.arg.kind === "eq") {
        return `${s.not}(${renderFormula(f.arg, 0, true, s, scope, constants)})`;
      }
      return s.not + renderFormula(f.arg, UNARY, open, s, scope, constants);
    case "and":
    case "or":
    case "implies":
    case "iff": {
      const prec = PRECEDENCE[f.kind];
      const wrap = prec < min;
      const rightOpen = wrap || open;
      const rightAssociative = f.kind === "implies";
      const left = renderFormula(f.left, rightAssociative ? prec + 1 : prec, false, s, scope, constants);
      const right = renderFormula(f.right, rightAssociative ? prec : prec + 1, rightOpen, s, scope, constants);
      const text = left + s.binary[f.kind] + right;
      return wrap ? `(${text})` : text;
    }
    case "forall":
    case "exists": {
      const { displayVars, body, nextScope } = bindQuantifierBlock(f, scope, constants);
      const text =
        s.quantifier[f.kind] +
        displayVars.map(s.name).join(s.varSeparator) +
        s.dot +
        renderFormula(body, 0, true, s, nextScope, constants);
      return open ? text : `(${text})`;
    }
  }
}

// ── TPTP (FOF) ──────────────────────────────────────────────────────────────

const TPTP_BINARY: Readonly<Record<Connective, string>> = { and: "&", or: "|", implies: "=>", iff: "<=>" };
const TPTP_QUANTIFIER: Readonly<Record<Quantifier, string>> = { forall: "!", exists: "?" };

function tptpQuantifierBlock(f: Quantified): [varIds: string[], body: Formula] {
  const vars = [f.var];
  let body = f.body;
  while (body.kind === f.kind && !vars.includes(body.var)) {
    vars.push(body.var);
    body = body.body;
  }
  return [vars, body];
}

/** TPTP variables must start with an upper-case letter; every distinct variable ID gets a unique TPTP name. */
function tptpVariables(node: Formula | Term): ReadonlyMap<string, string> {
  const names = new Map<string, string>();
  const taken = new Set<string>();

  const add = (id: string, rawLabel?: string): void => {
    if (names.has(id)) return;
    const label = rawLabel ?? id;
    let base = label.replace(/[^A-Za-z0-9_]/g, "_");
    base = /^[A-Za-z]/.test(base) ? base[0]!.toUpperCase() + base.slice(1) : `V${base}`;
    let candidate = base;
    for (let i = 1; taken.has(candidate); i++) candidate = `${base}_${i}`;
    taken.add(candidate);
    names.set(id, candidate);
  };

  for (const fv of freeVarTerms(node)) add(fv.name, fv.label);

  const visitTerm = (t: Term): void => {
    if (t.kind === "var") add(t.name, t.label);
    else for (const arg of t.args) visitTerm(arg);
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
        add(f.var, f.label);
        visitFormula(f.body);
        return;
      default:
        visitFormula(f.left);
        visitFormula(f.right);
    }
  };

  if (isTerm(node)) visitTerm(node);
  else visitFormula(node);
  return names;
}

/** Lower-case words and numerals are legal TPTP functors as-is; anything else is single-quoted. */
function tptpSymbol(name: string): string {
  if (/^[a-z][A-Za-z0-9_]*$/.test(name) || /^[0-9]+$/.test(name)) return name;
  return `'${name.replace(/\\/g, "\\\\").replace(/'/g, "\\'")}'`;
}

function tptpTerm(t: Term, names: ReadonlyMap<string, string>): string {
  if (t.kind === "var") return names.get(t.name)!;
  if (t.args.length === 0) return tptpSymbol(t.name);
  return `${tptpSymbol(t.name)}(${t.args.map((arg) => tptpTerm(arg, names)).join(", ")})`;
}

/** Every binary formula is parenthesised in TPTP FOF. */
function tptpFormula(f: Formula, names: ReadonlyMap<string, string>): string {
  switch (f.kind) {
    case "true":
      return "$true";
    case "false":
      return "$false";
    case "pred":
      return tptpTerm({ kind: "fn", name: f.name, args: f.args }, names);
    case "eq":
      return `${tptpTerm(f.left, names)} = ${tptpTerm(f.right, names)}`;
    case "not":
      if (f.arg.kind === "eq") return `${tptpTerm(f.arg.left, names)} != ${tptpTerm(f.arg.right, names)}`;
      if (f.arg.kind === "not" && f.arg.arg.kind === "eq") return `~ (${tptpFormula(f.arg, names)})`;
      return `~ ${tptpFormula(f.arg, names)}`;
    case "and":
    case "or":
    case "implies":
    case "iff":
      return `(${tptpFormula(f.left, names)} ${TPTP_BINARY[f.kind]} ${tptpFormula(f.right, names)})`;
    case "forall":
    case "exists": {
      const [vars, body] = tptpQuantifierBlock(f);
      const list = vars.map((id) => names.get(id)!).join(", ");
      return `${TPTP_QUANTIFIER[f.kind]} [${list}] : ${tptpFormula(body, names)}`;
    }
  }
}
