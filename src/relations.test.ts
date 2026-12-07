import { describe, expect, it } from "vitest";
import {
  and,
  BudgetExceededError,
  constant,
  counterexamples,
  defineModel,
  evaluate,
  exists,
  forall,
  implies,
  not,
  predicate,
  queryAssignments,
  sort,
  v,
} from "./index.js";

const Person = sort<string>("Person");
const Company = sort<string>("Company");
const City = sort<string>("City");
const Num = sort<number>("Num");

const WorksAt = predicate("WorksAt", Person, Company);
const LocatedIn = predicate("LocatedIn", Company, City);
const Knows = predicate("Knows", Person, Person);
const Edge = predicate("Edge", Num, Num);

const range = (n: number): number[] => Array.from({ length: n }, (_, i) => i);
const sortRows = (rows: readonly (readonly unknown[])[]): string[] => rows.map((r) => JSON.stringify(r)).sort();

describe("FiniteModel.relation", () => {
  const model = defineModel()
    .domain(Person, ["ann", "bob", "cy"])
    .domain(Company, ["acme", "globex"])
    .domain(City, ["paris", "oslo"])
    .relation(WorksAt, [["ann", "acme"], ["bob", "globex"], ["ann", "acme"]])
    .relation(LocatedIn, [["acme", "paris"], ["globex", "oslo"]]);

  it("answers atoms by tuple membership", () => {
    const acme = constant("acme", Company);
    const ann = constant("ann", Person);
    const cy = constant("cy", Person);
    expect(evaluate(WorksAt(ann, acme), model)).toBe(true);
    expect(evaluate(WorksAt(cy, acme), model)).toBe(false);
    expect(evaluate(forall(Person, (p) => implies(WorksAt(p, acme), exists(City, (c) => LocatedIn(acme, c)))), model)).toBe(true);
  });

  it("rejects tuples of the wrong arity or outside the domain, and undeclared domains", () => {
    expect(() => model.relation(WorksAt, [["ann"]] as never)).toThrow(/array of 2 values/);
    expect(() => model.relation(WorksAt, [["zed", "acme"]])).toThrow(/outside domain of sort "Person"/);
    expect(() => defineModel().relation(WorksAt, [])).toThrow(/must be declared before \.relation/);
    expect(() => model.relation((() => true) as never, [])).toThrow(TypeError);
  });

  it("distinguishes +0 and -0 like equality atoms do", () => {
    const zeros = defineModel().domain(Num, [0, -0, 1]).relation(Edge, [[-0, 1]]);
    const x = v(Num, "x");
    const one = constant("1", Num);
    expect(queryAssignments([x], Edge(x, one), zeros.const(one, 1)).rows).toEqual([[-0]]);
    expect(Object.is(queryAssignments([x], Edge(x, one), zeros.const(one, 1)).rows[0]![0], -0)).toBe(true);
  });

  it("a later pred() or relation() for the same symbol replaces the earlier one", () => {
    const ann = constant("ann", Person);
    const acme = constant("acme", Company);
    const replaced = model.pred(WorksAt, () => false);
    expect(evaluate(WorksAt(ann, acme), replaced)).toBe(false);
    expect(evaluate(WorksAt(ann, acme), replaced.relation(WorksAt, [["ann", "acme"]]))).toBe(true);
  });

  it("joins two relations on a shared variable, with constant and repeated arguments", () => {
    const p = v(Person, "p");
    const c = v(Company, "c");
    const city = v(City, "city");
    const joined = queryAssignments([p, c, city], and(WorksAt(p, c), LocatedIn(c, city)), model);
    expect(sortRows(joined.rows)).toEqual(sortRows([["ann", "acme", "paris"], ["bob", "globex", "oslo"]]));
    expect(joined.total).toBe(2);

    const paris = constant("paris", City);
    expect(queryAssignments([p], exists(Company, (co) => and(WorksAt(p, co), LocatedIn(co, paris))), model).rows)
      .toEqual([["ann"]]);
    expect(queryAssignments([c], LocatedIn(c, paris), model).rows).toEqual([["acme"]]);

    const knows = defineModel().domain(Person, ["ann", "bob"]).relation(Knows, [["ann", "ann"], ["ann", "bob"]]);
    expect(queryAssignments([p], Knows(p, p), knows).rows).toEqual([["ann"]]);
  });
});

describe("relation joins scale with the data", () => {
  // A chain 0→1→…→n-1 over a domain of size n.
  const n = 300;
  const chain = range(n - 1).map((i) => [i, i + 1] as const);
  const chainSet = new Set(chain.map(([a, b]) => `${a},${b}`));
  const relModel = defineModel().domain(Num, range(n)).relation(Edge, chain);
  const fnModel = defineModel().domain(Num, range(n)).pred(Edge, (a, b) => chainSet.has(`${a},${b}`));

  it("finds two-step paths with work proportional to the tuples, not the domain squared", () => {
    const [a, b, c] = [v(Num, "a"), v(Num, "b"), v(Num, "c")];
    const path = and(Edge(a, b), Edge(b, c));
    const fast = queryAssignments([a, b, c], path, relModel, { limit: 1000 });
    expect(fast.total).toBe(n - 2);
    expect(fast.steps).toBeLessThan(10 * n);

    const slow = queryAssignments([a, b, c], path, fnModel, { limit: 1000 });
    expect(sortRows(slow.rows)).toEqual(sortRows(fast.rows));
    expect(slow.steps).toBeGreaterThan(n * n);
  });

  it("counterexamples enumerate relation-backed premises", () => {
    const transitive = forall([Num, Num, Num], (a, b, c) => implies(and(Edge(a, b), Edge(b, c)), Edge(a, c)));
    const report = counterexamples(transitive, relModel, { limit: 3 });
    expect(report.holds).toBe(false);
    expect(report.checked).toBe(n - 2);
    expect(report.tuples).toEqual([[0, 1, 2], [1, 2, 3], [2, 3, 4]]);
    expect(report.truncated).toBe(true);
    expect(report.steps).toBeLessThan(20 * n);
  });

  it("matches callback predicates on random relations and mixed formulas", () => {
    let seed = 7;
    const rand = (k: number): number => {
      seed = (seed * 1103515245 + 12345) % 2147483648;
      return seed % k;
    };
    const P = predicate("P", Num, Num);
    const Q = predicate("Q", Num);
    for (let round = 0; round < 25; round++) {
      const size = 3 + rand(5);
      const tuples = range(rand(12)).map(() => [rand(size), rand(size)] as const);
      const qs = range(size).filter(() => rand(2) === 0);
      const set = new Set(tuples.map(([a, b]) => `${a},${b}`));
      const base = defineModel().domain(Num, range(size)).pred(Q, (x) => qs.includes(x));
      const asRelation = base.relation(P, tuples);
      const asCallback = base.pred(P, (a, b) => set.has(`${a},${b}`));
      const [x, y, z] = [v(Num, "x"), v(Num, "y"), v(Num, "z")];
      const two = constant("2", Num);
      const formulas = [
        and(P(x, y), P(y, z)),
        and(P(x, y), not(P(y, x)), Q(z)),
        and(P(x, x), Q(y), P(y, z)),
        and(P(x, two), P(two, z), Q(y)),
        and(Q(x), P(y, z)),
      ];
      for (const f of formulas) {
        const expected = queryAssignments([x, y, z], f, asCallback.const(two, 2 % size), { limit: 10_000 });
        const actual = queryAssignments([x, y, z], f, asRelation.const(two, 2 % size), { limit: 10_000 });
        expect(sortRows(actual.rows)).toEqual(sortRows(expected.rows));
        expect(actual.total).toBe(expected.total);
      }
    }
  });
});

describe("step and time budgets", () => {
  const n = 60;
  const model = defineModel().domain(Num, range(n)).pred(Edge, (a, b) => a < b);
  const [a, b, c] = [v(Num, "a"), v(Num, "b"), v(Num, "c")];

  it("queryAssignments returns partial rows when maxSteps runs out", () => {
    const res = queryAssignments([a, b, c], and(Edge(a, b), Edge(b, c)), model, { maxSteps: 500, limit: 10_000 });
    expect(res.exhausted).toBe(true);
    expect(res.steps).toBe(500);
    expect(res.total).toBeGreaterThan(0);
    expect(res.rows).toHaveLength(res.total);

    const complete = queryAssignments([a], Edge(a, a), model, { maxSteps: 10_000 });
    expect(complete).toMatchObject({ exhausted: false, total: 0 });
  });

  it("counterexamples reports holds as undefined when the budget runs out first", () => {
    const sentence = forall([Num, Num, Num], (x, y, z) => implies(and(Edge(x, y), Edge(y, z)), Edge(x, z)));
    const res = counterexamples(sentence, model, { maxSteps: 1000 });
    expect(res).toMatchObject({ holds: undefined, exhausted: true, violations: [] });
    expect(res.checked).toBeGreaterThan(0);
    expect(counterexamples(sentence, model.domain(Num, range(5)))).toMatchObject({ holds: true, exhausted: false });

    // A violation found before exhaustion still settles the answer.
    const broken = forall([Num, Num], (x, y) => Edge(x, y));
    expect(counterexamples(broken, model, { maxSteps: 200 })).toMatchObject({ holds: false, exhausted: true });
    const nonImplication = counterexamples(forall([Num, Num], (x, y) => not(Edge(x, y))), model, { maxSteps: 300 });
    expect(nonImplication.exhausted).toBe(true);
    expect(nonImplication.checked).toBeLessThan(n * n);
  });

  it("evaluate throws BudgetExceededError", () => {
    const heavy = forall([Num, Num, Num], (x, y, z) => implies(and(Edge(x, y), Edge(y, z)), Edge(x, z)));
    expect(() => evaluate(heavy, model, [], { maxSteps: 100 })).toThrow(BudgetExceededError);
    try {
      evaluate(heavy, model, [], { maxSteps: 100 });
    } catch (error) {
      expect(error).toMatchObject({ reason: "steps", steps: 100 });
    }
    expect(evaluate(heavy, model.domain(Num, range(4)), [], { maxSteps: 10_000 })).toBe(true);
  });

  it("enforces timeoutMs", () => {
    const res = queryAssignments([a, b, c], and(Edge(a, b), Edge(b, c)), model, { timeoutMs: 0, limit: 1 });
    // The clock is read every few hundred steps, so a zero timeout stops early but not instantly.
    expect(res.exhausted).toBe(true);
    expect(res.steps).toBeLessThan(n * n * n);
    expect(() => evaluate(forall([Num, Num, Num], (x, y, z) => Edge(x, x)), model, [], { timeoutMs: 0 }))
      .not.toThrow();
  });

  it("validates budget options", () => {
    expect(() => evaluate(Edge(v(Num), v(Num)), model, [], { maxSteps: -1 })).toThrow(RangeError);
    expect(() => queryAssignments([a], Edge(a, a), model, { maxSteps: 1.5 })).toThrow(RangeError);
    expect(() => counterexamples(forall(Num, (x) => Edge(x, x)), model, { timeoutMs: Number.NaN })).toThrow(RangeError);
  });
});
