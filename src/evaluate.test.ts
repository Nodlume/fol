import { describe, expect, it } from "vitest";
import {
  and,
  assign,
  constant,
  counterexamples,
  defineModel,
  eq,
  evaluate,
  exists,
  fn,
  forall,
  implies,
  neq,
  not,
  predicate,
  queryAssignments,
  sort,
  v,
} from "./index.js";

type PersonId = "socrates" | "plato";
const Person = sort<PersonId>("Person");
const Nat = sort<number>("Nat");

const socrates = constant("socrates", Person);
const plato = constant("plato", Person);
const zero = constant("0", Nat);
const two = constant("2", Nat);

const plus = fn("plus", [Nat, Nat], Nat);
const Human = predicate("Human", Person);
const Mortal = predicate("Mortal", Person);
const Age = predicate("Age", Person, Nat);
const Lt = predicate("Lt", Nat, Nat);

const GREEK_MODEL = defineModel()
  .domain(Person, ["socrates", "plato"])
  .domain(Nat, [0, 1, 2, 3])
  .const(socrates, "socrates")
  .const(zero, 0)
  .const(two, 2)
  .fn(plus, (a, b) => (a + b) % 4)
  .pred(Human, () => true)
  .pred(Mortal, () => true)
  .pred(Age, (p, n) => (p === "socrates" ? n === 2 : n === 1))
  .pred(Lt, (a, b) => a < b);

describe("defineModel and evaluate", () => {
  it("evaluates multi-sorted sentences, arithmetic functions, Herbrand constants, and bindings", () => {
    expect(GREEK_MODEL.hasSort(Person)).toBe(true);
    expect(GREEK_MODEL.getDomain(Nat)).toEqual([0, 1, 2, 3]);

    // `plato` was not passed to `.const()`, so Herbrand fallback resolves `"plato"` in `domain(Person)`.
    expect(evaluate(Age(socrates, two), GREEK_MODEL)).toBe(true);
    expect(evaluate(Age(plato, plus(two, two)), GREEK_MODEL)).toBe(false);
    expect(evaluate(eq(plus(two, two), zero), GREEK_MODEL)).toBe(true);

    // Every person has a unique age in {0,1,2,3}.
    const everyPersonHasAge = forall(Person, (p) => exists(Nat, (n) => Age(p, n)));
    expect(evaluate(everyPersonHasAge, GREEK_MODEL)).toBe(true);

    // Open formula evaluated with typed assign() bindings.
    const p = v(Person, "p");
    const n = v(Nat, "n");
    expect(evaluate(Age(p, n), GREEK_MODEL, [assign(p, "socrates"), assign(n, 2)])).toBe(true);
    expect(evaluate(Age(p, n), GREEK_MODEL, [assign(p, "socrates"), assign(n, 1)])).toBe(false);
  });

  it("supports object-identity domains via Object.is, closedWorld, and immutable chaining", () => {
    interface NodeObj {
      readonly id: number;
    }
    const n1: NodeObj = { id: 1 };
    const n2: NodeObj = { id: 2 };
    const NodeSort = sort<NodeObj>("Node");
    const root = constant("root", NodeSort);
    const Edge = predicate("Edge", NodeSort, NodeSort);
    const Unregistered = predicate("Unregistered", NodeSort);

    const base = defineModel({ closedWorld: true })
      .domain(NodeSort, [n1, n2, n1])
      .const(root, n1)
      .pred(Edge, (u, w) => u === n1 && w === n2);

    expect(base.getDomain(NodeSort)).toEqual([n1, n2]);

    // Fresh object `{ id: 1 }` is distinct under Object.is and rejected by `.const`.
    expect(() => base.const(root, { id: 1 })).toThrow(/outside domain/);

    // Closed-world treats uninterpreted predicates as false without mutating `base` on override.
    expect(evaluate(Unregistered(root), base)).toBe(false);
    const extended = base.pred(Unregistered, (u) => u === n1);
    expect(evaluate(Unregistered(root), extended)).toBe(true);
    expect(evaluate(Unregistered(root), base)).toBe(false);
  });

  it("enforces domain membership and symbol interpretation at run time", () => {
    const outOfRange = constant("nine", Nat);
    const badFn = fn("badFn", [Nat], Nat);
    const p = v(Person, "p");
    const n = v(Nat, "n");

    expect(() => defineModel().domain(Nat, [])).toThrow(/non-empty/);
    expect(() => defineModel().const(socrates, "socrates")).toThrow(/must be declared before/);
    expect(() => GREEK_MODEL.const(outOfRange, 9)).toThrow(/outside domain/);

    const strictNoHerbrand = defineModel({ herbrandConsts: false }).domain(Person, ["socrates", "plato"]);
    expect(() => evaluate(eq(plato, plato), strictNoHerbrand)).toThrow(/Uninterpreted constant "plato"/);

    const brokenFnModel = GREEK_MODEL.fn(badFn, (x) => x + 100);
    expect(() => evaluate(eq(badFn(zero), zero), brokenFnModel)).toThrow(/outside domain/);

    expect(() => evaluate(Human(p), GREEK_MODEL)).toThrow(/Unbound free variable "p"/);
    expect(() => evaluate(Lt(n, two), GREEK_MODEL, [assign(n, 99)])).toThrow(/outside domain/);
  });
});

describe("queryAssignments and counterexamples", () => {
  const Page = sort<string>("Page");
  const Phrase = sort<string>("Phrase");

  const Tool = predicate("Tool", Page);
  const BlogPost = predicate("BlogPost", Page);
  const Published = predicate("Published", Page);
  const HighTraffic = predicate("HighTraffic", Page);
  const linksTo = predicate("linksTo", Page, Page);
  const targetsPhrase = predicate("targetsPhrase", Page, Phrase);

  const calc = constant("/tools/unit-circle-calculator", Page);
  const unitCircle = constant("phrase:unit circle", Phrase);

  const SITE_MODEL = defineModel()
    .domain(Page, [
      "/tools/unit-circle-calculator",
      "/tools/rubric-builder",
      "/blog/rubric-tips",
      "/blog/trig-draft",
    ])
    .domain(Phrase, ["phrase:unit circle", "phrase:grading rubric"])
    .pred(Tool, (x) => x.startsWith("/tools/"))
    .pred(BlogPost, (x) => x.startsWith("/blog/"))
    .pred(Published, (x) => x === "/blog/rubric-tips")
    .pred(HighTraffic, (x) => x === "/tools/unit-circle-calculator" || x === "/tools/rubric-builder")
    .pred(
      linksTo,
      (from, to) =>
        (from === "/blog/rubric-tips" && to === "/tools/rubric-builder") ||
        (from === "/blog/trig-draft" && to === "/tools/unit-circle-calculator"),
    )
    .pred(targetsPhrase, (page, ph) => page === "/tools/unit-circle-calculator" && ph === "phrase:unit circle");

  it("queries multi-sorted open formulas with early conjunct pruning and limit truncation", () => {
    expect(evaluate(targetsPhrase(calc, unitCircle), SITE_MODEL)).toBe(true);

    let joinCalls = 0;
    const TrackedModel = SITE_MODEL.pred(linksTo, (from, to) => {
      joinCalls++;
      return (
        (from === "/blog/rubric-tips" && to === "/tools/rubric-builder") ||
        (from === "/blog/trig-draft" && to === "/tools/unit-circle-calculator")
      );
    });

    const t = v(Page, "t");
    const b = v(Page, "b");
    const query = and(Tool(t), BlogPost(b), not(Published(b)), linksTo(b, t));
    const res = queryAssignments([t, b], query, TrackedModel);

    expect(res).toMatchObject({
      exhausted: false,
      rows: [["/tools/unit-circle-calculator", "/blog/trig-draft"]],
      total: 1,
      truncated: false,
    });
    // Unary filters narrow `b` to 1 unpublished blog post and `t` to 2 tools -> only 2 join evaluations instead of 16.
    expect(joinCalls).toBe(2);

    // Limit truncation check on multi-sorted Cartesian query.
    const pVar = v(Person, "p");
    const nVar = v(Nat, "n");
    const limited = queryAssignments([pVar, nVar], Lt(zero, nVar), GREEK_MODEL, { limit: 2 });
    expect(limited.total).toBe(6);
    expect(limited.truncated).toBe(true);
    expect(limited.rows).toHaveLength(2);

    // Missing free variable in query list throws.
    expect(() => queryAssignments([t], query, SITE_MODEL)).toThrow(/missing from query variables/);
  });

  it("extracts multi-sorted counterexamples with disambiguated labels and quantifier-ordered tuples", () => {
    const invariant = forall(Page, "t", (t) =>
      implies(
        and(Tool(t), HighTraffic(t)),
        exists(Page, "b", (b) => and(BlogPost(b), Published(b), linksTo(b, t))),
      ),
    );
    expect(counterexamples(invariant, SITE_MODEL)).toMatchObject({
      exhausted: false,
      holds: false,
      checked: 2,
      violations: [{ t: "/tools/unit-circle-calculator" }],
      tuples: [["/tools/unit-circle-calculator"]],
      truncated: false,
    });

    const holdsInvariant = forall(Page, "t", (t) => implies(Tool(t), HighTraffic(t)));
    expect(counterexamples(holdsInvariant, SITE_MODEL)).toMatchObject({
      exhausted: false,
      holds: true,
      checked: 2,
      violations: [],
      tuples: [],
      truncated: false,
    });

    // Multi-sorted non-implication sentence with duplicate binder labels (`x`, `x1`).
    const nonImplication = forall(Person, "x", (p) =>
      forall(Nat, "x", (n) => implies(Age(p, n), eq(n, two))),
    );
    const report = counterexamples(nonImplication, GREEK_MODEL);
    expect(report).toMatchObject({
      exhausted: false,
      holds: false,
      checked: 2,
      violations: [{ x: "plato", x1: 1 }],
      tuples: [["plato", 1]],
      truncated: false,
    });

    // Non-implication top-level body exercises general negation path and multi-sorted domain product.
    const allEqual = forall([Person, Person], (u, w) => eq(u, w));
    const eqReport = counterexamples(allEqual, GREEK_MODEL, { limit: 1 });
    expect(eqReport.holds).toBe(false);
    expect(eqReport.checked).toBe(4);
    expect(eqReport.truncated).toBe(true);
    expect(eqReport.violations).toEqual([{ x: "socrates", y: "plato" }]);
    expect(eqReport.tuples).toEqual([["socrates", "plato"]]);

    // Open formulas are rejected by counterexamples.
    const openVar = v(Person, "p");
    expect(() => counterexamples(Human(openVar), GREEK_MODEL)).toThrow(/closed sentence/);
  });
});
