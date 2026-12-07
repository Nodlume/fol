/**
 * Text rendering of formulas and terms: precedence-aware ASCII, Unicode and LaTeX
 * output with display-label disambiguation, plus TPTP FOF output for external provers.
 */
import { hasUnsafeDisplayChars, isIdentifier, needsConstantQuotes, nextFreshName } from "./names.js";
import { check, freeVarTerms, isTerm, toNode } from "./ops.js";
import type { NodeInput } from "./ops.js";
import type { Connective, FnDecl, Formula, Quantified, Quantifier, Signature, Term } from "./types.js";

/**
 * Output notation for `print`. `"ascii"`, `"unicode"` and `"latex"` share one
 * precedence-based renderer and differ only in their symbol table; `"tptp"` uses a
 * separate renderer that parenthesises every binary connective and renames variables
 * to TPTP-legal upper-case identifiers.
 */
export type PrintStyle = "ascii" | "unicode" | "latex" | "tptp";

/** Options accepted by `print`. */
export interface PrintOptions {
  /** Output style. Defaults to `"ascii"`. */
  readonly style?: PrintStyle;
}

/**
 * Renders a formula, term, or typed `Expr` with minimal parentheses and automatic
 * scope-aware variable label disambiguation (`x`, `x1`, `x2`, ...) when distinct
 * variables in scope share the same display label.
 *
 * The `"tptp"` style is the exception: it parenthesises every binary formula and gives
 * each distinct variable ID one upper-case name for the whole formula (`X`, `X_1`, ...).
 */
export function print(input: NodeInput, options: PrintOptions = {}): string {
  const node = toNode(input);
  const style = options.style ?? "ascii";
  if (style === "tptp") {
    const names = tptpVariables(node);
    return isTerm(node) ? tptpTerm(node, names) : tptpFormula(node, names);
  }
  const symbols = SYMBOLS[style];
  if (!symbols) throw new RangeError(`Unknown print style "${String(style)}"`);
  const constants = collectConstantNames(node);
  const scope = createRootScope(node, constants);
  return isTerm(node) ? renderTerm(node, symbols, scope) : renderFormula(node, 0, true, symbols, scope, constants);
}

/**
 * Input to `tptpProblem`. Formulas must be closed sentences; multi-sorted problems are
 * automatically sort-relativized in TPTP FOF so distinct-cardinality sorts remain sound.
 */
export interface TptpProblem {
  /** Emitted in order as `fof(a1, axiom, ...)`, `fof(a2, axiom, ...)`, and so on. */
  readonly axioms?: readonly Formula[];
  /** Emitted after the axioms as `fof(goal, conjecture, ...)`; omitted when absent. */
  readonly conjecture?: Formula;
  /** Optional many-sorted signature supplying declarations for unannotated raw-AST symbols and extra sorts. */
  readonly signature?: Signature;
}

/** Renders a TPTP FOF problem file for external theorem provers such as Vampire or E. */
export function tptpProblem(problem: TptpProblem): string {
  const axioms = problem.axioms ?? [];
  const allSentences: Formula[] = problem.conjecture ? [...axioms, problem.conjecture] : [...axioms];

  for (const sentence of allSentences) {
    const fvs = freeVarTerms(sentence);
    if (fvs.length > 0) {
      const name = fvs[0]!.label ?? fvs[0]!.name;
      throw new Error(`tptpProblem requires closed sentences; free variable "${name}" is not bound by a quantifier`);
    }
    const diags = check(sentence, problem.signature);
    const fatal = diags.find(
      (d) =>
        d.code === "malformed" ||
        d.code === "sort-mismatch" ||
        d.code === "arity-mismatch" ||
        d.code === "wrong-kind" ||
        (problem.signature !== undefined && (d.code === "unknown-sort" || d.code === "unknown-symbol")),
    );
    if (fatal) {
      throw new Error(`Invalid formula in tptpProblem: ${fatal.message}`);
    }
  }

  const sorts = new Set<string>(problem.signature?.sorts ?? []);
  const usedSymbolNames = new Set<string>();
  const fnDecls = new Map<string, FnDecl>();
  const predDecls = new Map<string, (string | undefined)[]>();
  if (problem.signature) {
    for (const [name, decl] of problem.signature.fns) {
      usedSymbolNames.add(name);
      fnDecls.set(name, decl);
    }
    for (const [name, argSorts] of problem.signature.preds) {
      usedSymbolNames.add(name);
      predDecls.set(name, [...argSorts]);
    }
  }

  const inferTermSort = (t: Term, boundSorts: Map<string, string>): string | undefined => {
    if (t.kind === "var") {
      sorts.add(t.sort);
      return boundSorts.get(t.name) ?? t.sort;
    }
    if (t.kind !== "fn") throw unknownAstError("term", t);
    if (predDecls.has(t.name)) {
      throw new Error(`Symbol "${t.name}" cannot be used as both a predicate and a function/constant`);
    }
    usedSymbolNames.add(t.name);
    const argSorts = t.args.map((arg) => inferTermSort(arg, boundSorts));
    const retSort = t.sort ?? problem.signature?.fns.get(t.name)?.ret;
    if (retSort !== undefined) sorts.add(retSort);
    const existing = fnDecls.get(t.name);
    if (!existing && retSort !== undefined && argSorts.every((s): s is string => s !== undefined)) {
      fnDecls.set(t.name, { args: argSorts, ret: retSort });
    } else if (existing) {
      if (existing.args.length !== t.args.length) {
        throw new Error(`Function "${t.name}" used with conflicting arities ${existing.args.length} and ${t.args.length}`);
      }
      if (retSort !== undefined && retSort !== existing.ret) {
        throw new Error(`Function "${t.name}" used with conflicting return sorts "${existing.ret}" and "${retSort}"`);
      }
      for (let i = 0; i < argSorts.length; i++) {
        if (argSorts[i] !== undefined && argSorts[i] !== existing.args[i]) {
          throw new Error(
            `Argument ${i + 1} of "${t.name}" used with conflicting sorts "${existing.args[i]}" and "${argSorts[i]}"`,
          );
        }
      }
    }
    return retSort ?? existing?.ret;
  };

  const scanSentence = (f: Formula, boundSorts: Map<string, string>): void => {
    switch (f.kind) {
      case "true":
      case "false":
        return;
      case "pred": {
        if (fnDecls.has(f.name)) {
          throw new Error(`Symbol "${f.name}" cannot be used as both a function/constant and a predicate`);
        }
        usedSymbolNames.add(f.name);
        const argSorts = f.args.map((arg) => inferTermSort(arg, boundSorts));
        const existing = predDecls.get(f.name);
        if (!existing) {
          predDecls.set(f.name, argSorts);
        } else {
          if (existing.length !== argSorts.length) {
            throw new Error(
              `Predicate "${f.name}" used with conflicting arities ${existing.length} and ${argSorts.length}`,
            );
          }
          for (let i = 0; i < argSorts.length; i++) {
            const curSort = argSorts[i];
            const prevSort = existing[i];
            if (curSort !== undefined && prevSort !== undefined && curSort !== prevSort) {
              throw new Error(
                `Argument ${i + 1} of predicate "${f.name}" used with conflicting sorts "${prevSort}" and "${curSort}"`,
              );
            }
            if (prevSort === undefined && curSort !== undefined) {
              existing[i] = curSort;
            }
          }
        }
        return;
      }
      case "eq": {
        const leftSort = inferTermSort(f.left, boundSorts);
        const rightSort = inferTermSort(f.right, boundSorts);
        if (leftSort !== undefined && rightSort !== undefined && leftSort !== rightSort) {
          throw new Error(`Equality compares incompatible sorts "${leftSort}" and "${rightSort}"`);
        }
        return;
      }
      case "not":
        scanSentence(f.arg, boundSorts);
        return;
      case "and":
      case "or":
      case "implies":
      case "iff":
        scanSentence(f.left, boundSorts);
        scanSentence(f.right, boundSorts);
        return;
      case "forall":
      case "exists": {
        sorts.add(f.sort);
        const had = boundSorts.has(f.var);
        const prev = boundSorts.get(f.var);
        boundSorts.set(f.var, f.sort);
        try {
          scanSentence(f.body, boundSorts);
        } finally {
          if (had) boundSorts.set(f.var, prev!);
          else boundSorts.delete(f.var);
        }
        return;
      }
      default:
        throw unknownAstError("formula", f);
    }
  };

  for (const s of allSentences) scanSentence(s, new Map());

  // Single-sorted (or propositional) theories need no sort-guard predicates in FOF.
  if (sorts.size <= 1) {
    const lines = axioms.map((axiom, i) => `fof(a${i + 1}, axiom, ${print(axiom, { style: "tptp" })}).`);
    if (problem.conjecture) lines.push(`fof(goal, conjecture, ${print(problem.conjecture, { style: "tptp" })}).`);
    return lines.length === 0 ? "\n" : lines.join("\n") + "\n";
  }

  // Verify every constant/function used in a multi-sorted problem has known argument & return sorts.
  const ensureTypedTerms = (t: Term): void => {
    if (t.kind === "var") return;
    const decl = fnDecls.get(t.name);
    if (!decl) {
      throw new Error(
        `Multi-sorted tptpProblem requires sort metadata on "${t.name}"; pass a Signature or construct symbols with constant()/fn()`,
      );
    }
    if (decl.args.length !== t.args.length) {
      throw new Error(`Function "${t.name}" used with conflicting arities ${decl.args.length} and ${t.args.length}`);
    }
    for (const arg of t.args) ensureTypedTerms(arg);
  };
  const walkEnsureTyped = (f: Formula): void => {
    switch (f.kind) {
      case "true":
      case "false":
        return;
      case "pred":
        for (const arg of f.args) ensureTypedTerms(arg);
        return;
      case "eq":
        ensureTypedTerms(f.left);
        ensureTypedTerms(f.right);
        return;
      case "not":
        walkEnsureTyped(f.arg);
        return;
      case "and":
      case "or":
      case "implies":
      case "iff":
        walkEnsureTyped(f.left);
        walkEnsureTyped(f.right);
        return;
      case "forall":
      case "exists":
        walkEnsureTyped(f.body);
        return;
    }
  };
  for (const s of allSentences) walkEnsureTyped(s);

  const sortPredicates = new Map<string, string>();
  for (const sortName of [...sorts].sort()) {
    const clean = sortName.replace(/[^A-Za-z0-9_]/g, "_").toLowerCase();
    let predName = `s_${clean || "sort"}`;
    let idx = 1;
    while (usedSymbolNames.has(predName)) {
      predName = `s_${clean || "sort"}_${idx++}`;
    }
    usedSymbolNames.add(predName);
    sortPredicates.set(sortName, predName);
  }

  const lines: string[] = [];
  let sortAxIndex = 1;
  for (const [, predName] of sortPredicates) {
    lines.push(`fof(sort_nonempty_${sortAxIndex++}, axiom, ? [X] : ${tptpSymbol(predName)}(X)).`);
  }

  for (const [fnName, decl] of fnDecls) {
    const retPred = sortPredicates.get(decl.ret)!;
    if (decl.args.length === 0) {
      lines.push(`fof(sort_type_${sortAxIndex++}, axiom, ${tptpSymbol(retPred)}(${tptpSymbol(fnName)})).`);
    } else {
      const vars = decl.args.map((_, i) => `X_${i + 1}`);
      const guards = decl.args.map((argSort, i) => `${tptpSymbol(sortPredicates.get(argSort)!)}(${vars[i]!})`);
      const premise = guards.reduce((l, r) => `(${l} & ${r})`);
      const appText = `${tptpSymbol(fnName)}(${vars.join(", ")})`;
      lines.push(
        `fof(sort_type_${sortAxIndex++}, axiom, ! [${vars.join(", ")}] : (${premise} => ${tptpSymbol(retPred)}(${appText}))).`,
      );
    }
  }

  const relativize = (f: Formula): Formula => {
    switch (f.kind) {
      case "true":
      case "false":
      case "pred":
      case "eq":
        return f;
      case "not":
        return { kind: "not", arg: relativize(f.arg) };
      case "and":
      case "or":
      case "implies":
      case "iff":
        return { kind: f.kind, left: relativize(f.left), right: relativize(f.right) };
      case "forall": {
        const guard: Formula = {
          kind: "pred",
          name: sortPredicates.get(f.sort)!,
          args: [{ kind: "var", name: f.var, sort: f.sort, ...(f.label !== undefined ? { label: f.label } : {}) }],
        };
        return {
          kind: "forall",
          var: f.var,
          sort: f.sort,
          ...(f.label !== undefined ? { label: f.label } : {}),
          body: { kind: "implies", left: guard, right: relativize(f.body) },
        };
      }
      case "exists": {
        const guard: Formula = {
          kind: "pred",
          name: sortPredicates.get(f.sort)!,
          args: [{ kind: "var", name: f.var, sort: f.sort, ...(f.label !== undefined ? { label: f.label } : {}) }],
        };
        return {
          kind: "exists",
          var: f.var,
          sort: f.sort,
          ...(f.label !== undefined ? { label: f.label } : {}),
          body: { kind: "and", left: guard, right: relativize(f.body) },
        };
      }
    }
  };

  axioms.forEach((axiom, i) => {
    lines.push(`fof(a${i + 1}, axiom, ${print(relativize(axiom), { style: "tptp" })}).`);
  });
  if (problem.conjecture) {
    lines.push(`fof(goal, conjecture, ${print(relativize(problem.conjecture), { style: "tptp" })}).`);
  }
  return lines.join("\n") + "\n";
}

// ── Scope & Variable Disambiguation ─────────────────────────────────────────

function unknownAstError(what: string, node: unknown): TypeError {
  const kind = typeof node === "object" && node !== null ? (node as { kind?: unknown }).kind : undefined;
  const shown = typeof kind === "string" ? JSON.stringify(kind) : typeof kind;
  return new TypeError(`Unknown ${what} kind ${shown}`);
}

interface PrintScope {
  readonly varNames: Map<string, string>;
  readonly usedDisplay: Set<string>;
  readonly reserved: Set<string>;
  readonly cursors: Map<string, number>;
}

function collectConstantNames(node: Formula | Term): ReadonlySet<string> {
  const out = new Set<string>();
  const visitTerm = (t: Term): void => {
    if (!t || typeof t !== "object") throw new TypeError("Expected a term object");
    if (t.kind === "fn") {
      if (t.args.length === 0) out.add(t.name);
      else for (const arg of t.args) visitTerm(arg);
    } else if (t.kind !== "var") {
      throw unknownAstError("term", t);
    }
  };
  const visitFormula = (rootFormula: Formula): void => {
    const stack: Formula[] = [rootFormula];
    while (stack.length > 0) {
      const f = stack.pop()!;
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
          stack.push(f.arg);
          break;
        case "forall":
        case "exists":
          stack.push(f.body);
          break;
        case "and":
        case "or":
        case "implies":
        case "iff":
          stack.push(f.right, f.left);
          break;
        default:
          throw unknownAstError("formula", f);
      }
    }
  };
  if (isTerm(node)) visitTerm(node);
  else visitFormula(node);
  return out;
}

function createRootScope(node: Formula | Term, constants: ReadonlySet<string>): PrintScope {
  const varNames = new Map<string, string>();
  const usedDisplay = new Set<string>();
  const reserved = new Set<string>(constants);
  const cursors = new Map<string, number>();
  const freeVarsList = freeVarTerms(node);

  for (const v of freeVarsList) {
    reserved.add(v.label ?? v.name);
  }

  for (const v of freeVarsList) {
    const base = v.label ?? v.name;
    let display: string;
    if (!usedDisplay.has(base) && !constants.has(base)) {
      display = base;
    } else {
      display = nextFreshName(base, reserved, cursors);
      reserved.add(display);
    }
    usedDisplay.add(display);
    varNames.set(v.name, display);
  }

  // Bound scopes only need `usedDisplay ∪ constants`, not unused requested free labels that got renamed.
  const blockReserved = new Set<string>(constants);
  for (const d of usedDisplay) blockReserved.add(d);
  return { varNames, usedDisplay, reserved: blockReserved, cursors: new Map() };
}

interface QuantifierRollback {
  readonly prevVarNames: Array<readonly [string, string | undefined]>;
  readonly addedDisplay: string[];
  readonly addedReserved: string[];
  readonly prevCursors: Array<readonly [string, number | undefined]>;
}

function enterQuantifierBlock(
  f: Quantified,
  scope: PrintScope,
  constants: ReadonlySet<string>,
): { readonly displayVars: string[]; readonly body: Formula; readonly rollback: QuantifierRollback } {
  const { varNames, usedDisplay, reserved, cursors } = scope;
  const blockIds = new Set<string>();
  const displayVars: string[] = [];
  const prevVarNames: Array<readonly [string, string | undefined]> = [];
  const addedDisplay: string[] = [];
  const addedReserved: string[] = [];
  const prevCursors: Array<readonly [string, number | undefined]> = [];
  const seenCursorRoots = new Set<string>();

  let current: Formula = f;
  while (current.kind === f.kind && !blockIds.has(current.var)) {
    blockIds.add(current.var);
    const existingForSameId = varNames.get(current.var);
    let display: string;
    if (existingForSameId !== undefined) {
      display = existingForSameId;
    } else {
      const base = current.label ?? current.var;
      if (!usedDisplay.has(base) && !constants.has(base)) {
        display = base;
      } else {
        const root = base.replace(/[0-9]+$/, "") || base;
        if (!seenCursorRoots.has(root)) {
          seenCursorRoots.add(root);
          prevCursors.push([root, cursors.get(root)]);
        }
        display = nextFreshName(base, reserved, cursors);
      }
      if (!usedDisplay.has(display)) {
        usedDisplay.add(display);
        addedDisplay.push(display);
      }
      if (!reserved.has(display)) {
        reserved.add(display);
        addedReserved.push(display);
      }
      prevVarNames.push([current.var, undefined]);
      varNames.set(current.var, display);
    }
    displayVars.push(display);
    current = current.body;
  }

  return {
    displayVars,
    body: current,
    rollback: { prevVarNames, addedDisplay, addedReserved, prevCursors },
  };
}

function exitQuantifierBlock(scope: PrintScope, rollback: QuantifierRollback): void {
  for (let i = rollback.prevVarNames.length - 1; i >= 0; i--) {
    const [id, prev] = rollback.prevVarNames[i]!;
    if (prev === undefined) scope.varNames.delete(id);
    else scope.varNames.set(id, prev);
  }
  for (const d of rollback.addedDisplay) scope.usedDisplay.delete(d);
  for (const r of rollback.addedReserved) scope.reserved.delete(r);
  for (const [root, prev] of rollback.prevCursors) {
    if (prev === undefined) scope.cursors.delete(root);
    else scope.cursors.set(root, prev);
  }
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

function escapeQuotedString(value: string): string {
  let out = '"';
  for (let i = 0; i < value.length; i++) {
    const ch = value[i]!;
    const code = value.charCodeAt(i);
    if (ch === "\\") out += "\\\\";
    else if (ch === '"') out += '\\"';
    else if (ch === "\n") out += "\\n";
    else if (ch === "\r") out += "\\r";
    else if (ch === "\t") out += "\\t";
    else if (
      code < 0x20 ||
      (code >= 0x7f && code <= 0x9f) ||
      code === 0x061c ||
      code === 0x200e ||
      code === 0x200f ||
      (code >= 0x2028 && code <= 0x202e) ||
      (code >= 0x2066 && code <= 0x2069)
    ) {
      out += `\\u${code.toString(16).padStart(4, "0")}`;
    } else {
      out += ch;
    }
  }
  return out + '"';
}

const plain = (name: string): string =>
  isIdentifier(name) && !hasUnsafeDisplayChars(name) ? name : escapeQuotedString(name);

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

function escapeLatexText(value: string): string {
  let out = "";
  for (let i = 0; i < value.length; i++) {
    const ch = value[i]!;
    const code = value.charCodeAt(i);
    switch (ch) {
      case "\\":
        out += "\\textbackslash{}";
        break;
      case "{":
        out += "\\{";
        break;
      case "}":
        out += "\\}";
        break;
      case "#":
      case "$":
      case "%":
      case "&":
      case "_":
        out += `\\${ch}`;
        break;
      case "~":
        out += "\\textasciitilde{}";
        break;
      case "^":
        out += "\\textasciicircum{}";
        break;
      case '"':
        out += "\\textquotedbl{}";
        break;
      default:
        if (
          code < 0x20 ||
          (code >= 0x7f && code <= 0x9f) ||
          code === 0x061c ||
          code === 0x200e ||
          code === 0x200f ||
          (code >= 0x2028 && code <= 0x202e) ||
          (code >= 0x2066 && code <= 0x2069)
        ) {
          out += `\\texttt{\\textbackslash{}u${code.toString(16).padStart(4, "0")}}`;
        } else {
          out += ch;
        }
    }
  }
  return out;
}

/** `x`, `x1`, `x'` stay math italics (with subscript); multi-letter names become `\mathit{...}`. */
function latexName(name: string): string {
  const short = /^([A-Za-z])([0-9]*)('*)$/.exec(name);
  if (short) return short[1]! + (short[2] ? `_{${short[2]}}` : "") + short[3]!;
  if (/^[0-9]+$/.test(name)) return name;
  if (!isIdentifier(name) || hasUnsafeDisplayChars(name)) {
    return latexQuotedConstant(name);
  }
  return `\\mathit{${escapeLatexText(name)}}`;
}

function latexQuotedConstant(name: string): string {
  return `\\text{\\texttt{"${escapeLatexText(name)}"}}`;
}

const PRECEDENCE: Readonly<Record<Connective, number>> = { iff: 1, implies: 2, or: 3, and: 4 };
const UNARY = 5;

function renderTerm(t: Term, s: Symbols, scope: PrintScope): string {
  if (t.kind === "var") {
    const display = scope.varNames.get(t.name) ?? t.label ?? t.name;
    return s.name(display);
  }
  if (t.kind !== "fn") throw unknownAstError("term", t);
  if (t.args.length === 0) {
    if (needsConstantQuotes(t.name) || hasUnsafeDisplayChars(t.name)) {
      return s.name === latexName ? latexQuotedConstant(t.name) : escapeQuotedString(t.name);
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
    case "not": {
      if (f.arg.kind === "eq") return renderTerm(f.arg.left, s, scope) + s.neq + renderTerm(f.arg.right, s, scope);
      let negCount = 0;
      let cur: Formula = f;
      while (cur.kind === "not" && cur.arg.kind !== "eq") {
        if (cur.arg.kind === "not" && cur.arg.arg.kind === "eq") {
          return `${s.not.repeat(negCount + 1)}(${renderFormula(cur.arg, 0, true, s, scope, constants)})`;
        }
        negCount++;
        cur = cur.arg;
      }
      return s.not.repeat(negCount) + renderFormula(cur, UNARY, open, s, scope, constants);
    }
    case "and":
    case "or":
    case "iff": {
      const prec = PRECEDENCE[f.kind];
      const wrap = prec < min;
      const rightOpen = wrap || open;
      const rights: Formula[] = [];
      let leftmost: Formula = f;
      while (leftmost.kind === f.kind) {
        rights.push(leftmost.right);
        leftmost = leftmost.left;
      }
      const parts: string[] = [renderFormula(leftmost, prec, false, s, scope, constants)];
      for (let i = rights.length - 1; i >= 0; i--) {
        parts.push(renderFormula(rights[i]!, prec + 1, i === 0 ? rightOpen : false, s, scope, constants));
      }
      const text = parts.join(s.binary[f.kind]);
      return wrap ? `(${text})` : text;
    }
    case "implies": {
      const prec = PRECEDENCE.implies;
      const wrap = prec < min;
      const rightOpen = wrap || open;
      const parts: string[] = [];
      let cur: Formula = f;
      while (cur.kind === "implies") {
        parts.push(renderFormula(cur.left, prec + 1, false, s, scope, constants));
        cur = cur.right;
      }
      parts.push(renderFormula(cur, prec, rightOpen, s, scope, constants));
      const text = parts.join(s.binary.implies);
      return wrap ? `(${text})` : text;
    }
    case "forall":
    case "exists": {
      const { displayVars, body, rollback } = enterQuantifierBlock(f, scope, constants);
      try {
        const text =
          s.quantifier[f.kind] +
          displayVars.map(s.name).join(s.varSeparator) +
          s.dot +
          renderFormula(body, 0, true, s, scope, constants);
        return open ? text : `(${text})`;
      } finally {
        exitQuantifierBlock(scope, rollback);
      }
    }
    default:
      throw unknownAstError("formula", f);
  }
}

// ── TPTP (FOF) ──────────────────────────────────────────────────────────────

const TPTP_BINARY: Readonly<Record<Connective, string>> = { and: "&", or: "|", implies: "=>", iff: "<=>" };
const TPTP_QUANTIFIER: Readonly<Record<Quantifier, string>> = { forall: "!", exists: "?" };

function tptpQuantifierBlock(f: Quantified): [varIds: string[], body: Formula] {
  const seen = new Set<string>([f.var]);
  const vars = [f.var];
  let body = f.body;
  while (body.kind === f.kind && !seen.has(body.var)) {
    seen.add(body.var);
    vars.push(body.var);
    body = body.body;
  }
  return [vars, body];
}

/** TPTP variables must start with an upper-case letter; every distinct variable ID gets a unique TPTP name. */
function tptpVariables(node: Formula | Term): ReadonlyMap<string, string> {
  const names = new Map<string, string>();
  const taken = new Set<string>();
  const cursors = new Map<string, number>();

  const add = (id: string, rawLabel?: string): void => {
    if (names.has(id)) return;
    const label = rawLabel ?? id;
    let base = label.replace(/[^A-Za-z0-9_]/g, "_");
    base = /^[A-Za-z]/.test(base) ? base[0]!.toUpperCase() + base.slice(1) : `V${base}`;
    let candidate = base;
    if (taken.has(candidate)) {
      let i = cursors.get(base) ?? 1;
      while (taken.has(`${base}_${i}`)) i++;
      candidate = `${base}_${i}`;
      cursors.set(base, i + 1);
    }
    taken.add(candidate);
    names.set(id, candidate);
  };

  for (const fv of freeVarTerms(node)) add(fv.name, fv.label);

  const visitTerm = (t: Term): void => {
    if (t.kind === "var") add(t.name, t.label);
    else if (t.kind === "fn") for (const arg of t.args) visitTerm(arg);
    else throw unknownAstError("term", t);
  };

  const visitFormula = (rootFormula: Formula): void => {
    const stack: Formula[] = [rootFormula];
    while (stack.length > 0) {
      const f = stack.pop()!;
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
          stack.push(f.arg);
          break;
        case "forall":
        case "exists":
          add(f.var, f.label);
          stack.push(f.body);
          break;
        case "and":
        case "or":
        case "implies":
        case "iff":
          stack.push(f.right, f.left);
          break;
        default:
          throw unknownAstError("formula", f);
      }
    }
  };

  if (isTerm(node)) visitTerm(node);
  else visitFormula(node);
  return names;
}

/** Lower-case words and canonical numerals are legal TPTP functors as-is; anything else is single-quoted. */
function tptpSymbol(name: string): string {
  if ((/^[a-z][A-Za-z0-9_]*$/.test(name) || /^(?:0|[1-9][0-9]*)$/.test(name)) && !hasUnsafeDisplayChars(name)) {
    return name;
  }
  let escaped = "";
  for (let i = 0; i < name.length; i++) {
    const ch = name[i]!;
    const code = name.charCodeAt(i);
    if (ch === "\\") escaped += "\\\\";
    else if (ch === "'") escaped += "\\'";
    else if (ch === "\n") escaped += "\\n";
    else if (ch === "\r") escaped += "\\r";
    else if (ch === "\t") escaped += "\\t";
    else if (
      code < 0x20 ||
      (code >= 0x7f && code <= 0x9f) ||
      code === 0x061c ||
      code === 0x200e ||
      code === 0x200f ||
      (code >= 0x2028 && code <= 0x202e) ||
      (code >= 0x2066 && code <= 0x2069)
    ) {
      escaped += `\\u${code.toString(16).padStart(4, "0")}`;
    } else {
      escaped += ch;
    }
  }
  return `'${escaped}'`;
}

function tptpTerm(t: Term, names: ReadonlyMap<string, string>): string {
  if (t.kind === "var") return names.get(t.name)!;
  if (t.kind !== "fn") throw unknownAstError("term", t);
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
    case "not": {
      if (f.arg.kind === "eq") return `${tptpTerm(f.arg.left, names)} != ${tptpTerm(f.arg.right, names)}`;
      let negCount = 0;
      let cur: Formula = f;
      while (cur.kind === "not" && cur.arg.kind !== "eq") {
        if (cur.arg.kind === "not" && cur.arg.arg.kind === "eq") {
          return `${"~ ".repeat(negCount + 1)}(${tptpFormula(cur.arg, names)})`;
        }
        negCount++;
        cur = cur.arg;
      }
      return `${"~ ".repeat(negCount)}${tptpFormula(cur, names)}`;
    }
    case "and":
    case "or":
    case "iff": {
      const op = TPTP_BINARY[f.kind];
      const rights: Formula[] = [];
      let leftmost: Formula = f;
      while (leftmost.kind === f.kind) {
        rights.push(leftmost.right);
        leftmost = leftmost.left;
      }
      let acc = tptpFormula(leftmost, names);
      for (let i = rights.length - 1; i >= 0; i--) {
        acc = `(${acc} ${op} ${tptpFormula(rights[i]!, names)})`;
      }
      return acc;
    }
    case "implies": {
      const op = TPTP_BINARY.implies;
      const lefts: Formula[] = [];
      let rightmost: Formula = f;
      while (rightmost.kind === "implies") {
        lefts.push(rightmost.left);
        rightmost = rightmost.right;
      }
      let acc = tptpFormula(rightmost, names);
      for (let i = lefts.length - 1; i >= 0; i--) {
        acc = `(${tptpFormula(lefts[i]!, names)} ${op} ${acc})`;
      }
      return acc;
    }
    case "forall":
    case "exists": {
      const [vars, body] = tptpQuantifierBlock(f);
      const list = vars.map((id) => names.get(id)!).join(", ");
      const renderedBody =
        body.kind === "not" && body.arg.kind === "eq" ? `(${tptpFormula(body, names)})` : tptpFormula(body, names);
      return `${TPTP_QUANTIFIER[f.kind]} [${list}] : ${renderedBody}`;
    }
    default:
      throw unknownAstError("formula", f);
  }
}
