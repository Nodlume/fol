import { describe, expect, it } from "vitest";
import {
  and,
  bottom,
  constant,
  eq,
  exists,
  fn,
  forall,
  iff,
  implies,
  neq,
  not,
  or,
  predicate,
  print,
  sort,
  tptpProblem,
  top,
  v,
  type Formula,
} from "./index.js";

const Person = sort("Person");
const Page = sort("Page");

const a = constant("a", Person);
const b = constant("b", Person);
const socrates = constant("socrates", Person);
const zero = constant("0", Person);
const calcUrl = constant("/tools/unit-circle-calculator", Page);
const phrase = constant("phrase:unit circle", Page);

const f = fn("f", [Person, Person], Person);
const P = predicate("P", Person);
const Q = predicate("Q", Person, Person);
const R = predicate("R", Person, Person, Person);
const Likes = predicate("Likes", Person, Person);
const targetsPhrase = predicate("targetsPhrase", Page, Page);

const p = predicate("p")();
const q = predicate("q")();
const r = predicate("r")();
const allP = forall(Person, "x", (x) => P(x));

describe("print: ascii", () => {
  it("omits redundant parentheses while preserving precedence-sensitive ones", () => {
    expect(print(implies(or(and(p, q), not(r)), iff(p, q)))).toBe("p & q | ~r -> (p <-> q)");
    expect(print(iff(implies(or(and(not(p), q), r), p), q))).toBe("~p & q | r -> p <-> q");

    expect(print(and(p, or(q, r)))).toBe("p & (q | r)");
    expect(print(not(and(p, q)))).toBe("~(p & q)");
    expect(print(implies(implies(p, q), r))).toBe("(p -> q) -> r");
    expect(print(and(p, and(q, r)))).toBe("p & (q & r)");
    expect(print(and(p, q, r))).toBe("p & q & r");
    expect(print(implies(p, implies(q, r)))).toBe("p -> q -> r");
  });

  it("prints Expr handles, raw Terms, constants, and equalities", () => {
    const x = v(Person, "x");
    expect(print(socrates)).toBe("socrates");
    expect(print(f(a, x))).toBe("f(a, x)");
    expect(print(f(a, x).term)).toBe("f(a, x)");
    expect(print(eq(a, b))).toBe("a = b");
    expect(print(neq(a, b))).toBe("a != b");
    expect(print(not(neq(a, b)))).toBe("~(a != b)");
    expect(print(and(top, bottom))).toBe("true & false");
  });

  it("merges adjacent same-kind quantifiers and parenthesises non-trailing quantifiers", () => {
    expect(print(forall([[Person, "x"], [Person, "y"]], (x, y) => exists(Person, "z", (z) => R(x, y, z))))).toBe(
      "forall x y. exists z. R(x, y, z)",
    );

    expect(print(implies(allP, q))).toBe("(forall x. P(x)) -> q");
    expect(print(implies(q, allP))).toBe("q -> forall x. P(x)");
    expect(print(or(and(p, allP), q))).toBe("p & (forall x. P(x)) | q");
    expect(print(and(p, or(q, allP)))).toBe("p & (q | forall x. P(x))");
    expect(print(and(not(allP), q))).toBe("~(forall x. P(x)) & q");
    expect(print(not(forall(Person, "x", (x) => and(P(x), q))))).toBe("~forall x. P(x) & q");
  });

  it("disambiguates distinct variables sharing a display label in overlapping scopes", () => {
    // Nested quantifiers with identical labels never shadow each other in output.
    const nested = forall(Person, "x", (x1) => forall(Person, "x", (x2) => Likes(x1, x2)));
    expect(print(nested)).toBe("forall x x1. Likes(x, x1)");
    expect(print(nested, { style: "unicode" })).toBe("∀x x1. Likes(x, x1)");

    // Distinct free variables with identical labels are disambiguated.
    const free1 = v(Person, "x");
    const free2 = v(Person, "x");
    expect(print(Likes(free1, free2))).toBe("Likes(x, x1)");

    // Inner binder avoids colliding with enclosing free variable label.
    expect(print(forall(Person, "x", (bound) => Likes(free1, bound)))).toBe("forall x1. Likes(x, x1)");

    // Sibling non-overlapping quantifiers cleanly reuse "x".
    const siblings = and(
      forall(Person, "x", (x1) => P(x1)),
      forall(Person, "x", (x2) => P(x2)),
    );
    expect(print(siblings)).toBe("(forall x. P(x)) & forall x. P(x)");

    // Hand-built AST re-binding the exact same variable ID splits the quantifier block.
    const sameIdRebound: Formula = {
      kind: "forall",
      var: "v_same",
      sort: "Person",
      label: "x",
      body: {
        kind: "forall",
        var: "v_same",
        sort: "Person",
        label: "x",
        body: { kind: "pred", name: "P", args: [{ kind: "var", name: "v_same", sort: "Person", label: "x" }] },
      },
    };
    expect(print(sameIdRebound)).toBe("forall x. forall x. P(x)");
  });
});

describe("print: unicode, latex, tptp, and quoted constants", () => {
  const sample = forall(Person, "x", (x) =>
    implies(and(P(x), neq(x, a)), exists(Person, "y", (y) => or(not(Q(x, y)), bottom))),
  );

  it("prints unicode", () => {
    expect(print(sample, { style: "unicode" })).toBe("∀x. P(x) ∧ x ≠ a → ∃y. ¬Q(x, y) ∨ ⊥");
  });

  it("prints latex", () => {
    expect(print(sample, { style: "latex" })).toBe(
      "\\forall x.\\, P(x) \\land x \\neq a \\rightarrow \\exists y.\\, \\lnot Q(x, y) \\lor \\bot",
    );
    const isHuman = predicate("is_human", Person, Person);
    const named = forall(Person, "x1", (x) => isHuman(x, socrates));
    expect(print(named, { style: "latex" })).toBe(
      "\\forall x_{1}.\\, \\mathit{is\\_human}(x_{1}, \\mathit{socrates})",
    );
  });

  it("prints quoted constants across all four styles", () => {
    const atom = targetsPhrase(calcUrl, phrase);
    expect(print(atom, { style: "ascii" })).toBe(
      'targetsPhrase("/tools/unit-circle-calculator", "phrase:unit circle")',
    );
    expect(print(atom, { style: "unicode" })).toBe(
      'targetsPhrase("/tools/unit-circle-calculator", "phrase:unit circle")',
    );
    expect(print(atom, { style: "latex" })).toContain("\\texttt{");
    expect(print(atom, { style: "tptp" })).toBe(
      "targetsPhrase('/tools/unit-circle-calculator', 'phrase:unit circle')",
    );
  });

  it("prints TPTP FOF formulas and full problem files", () => {
    expect(print(sample, { style: "tptp" })).toBe(
      "! [X] : (('P'(X) & X != a) => ? [Y] : (~ 'Q'(X, Y) | $false))",
    );
    expect(print(forall([[Person, "x"], [Person, "X"]], (u, w) => eq(u, w)), { style: "tptp" })).toBe(
      "! [X, X_1] : X = X_1",
    );
    const apostrophePred = predicate("it's", Person);
    expect(print(apostrophePred(zero), { style: "tptp" })).toBe("'it\\'s'(0)");

    const human = predicate("human", Person);
    const mortal = predicate("mortal", Person);
    const problemText = tptpProblem({
      axioms: [forall(Person, "x", (x) => implies(human(x), mortal(x))), human(socrates)],
      conjecture: mortal(socrates),
    });
    expect(problemText).toBe(
      [
        "fof(a1, axiom, ! [X] : (human(X) => mortal(X))).",
        "fof(a2, axiom, human(socrates)).",
        "fof(goal, conjecture, mortal(socrates)).",
        "",
      ].join("\n"),
    );
  });
});
