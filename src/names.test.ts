import { describe, it, expect } from "vitest";
import {
  RESERVED_WORDS,
  IDENTIFIER_SOURCE,
  freshName,
  isConstantName,
  isIdentifier,
  isNumeral,
  needsConstantQuotes,
} from "./names.js";

describe("isIdentifier", () => {
  it("accepts letters, underscores, digits, primes, and unicode letters", () => {
    for (const name of ["x", "_x", "socrates", "P2", "x'", "x_1'", "α", "Émile"]) {
      expect(isIdentifier(name)).toBe(true);
    }
  });

  it("rejects empty, digit-leading, punctuated, and spaced names", () => {
    for (const name of ["", "1x", "'x", "a-b", "a b", "/tools/foo", "x.y"]) {
      expect(isIdentifier(name)).toBe(false);
    }
  });

  it("rejects every reserved word but allows near-misses", () => {
    for (const word of RESERVED_WORDS) expect(isIdentifier(word)).toBe(false);
    expect(isIdentifier("Not")).toBe(true);
    expect(isIdentifier("notx")).toBe(true);
  });

  it("exposes a source usable to build an equivalent regex", () => {
    const re = new RegExp(`^${IDENTIFIER_SOURCE}$`, "u");
    expect(re.test("abc'")).toBe(true);
    expect(re.test("1abc")).toBe(false);
  });
});

describe("isNumeral", () => {
  it("accepts only non-empty decimal digit strings", () => {
    expect(isNumeral("0")).toBe(true);
    expect(isNumeral("0042")).toBe(true);
    for (const s of ["", "-1", "1.5", "1a", " 1"]) expect(isNumeral(s)).toBe(false);
  });
});

describe("isConstantName", () => {
  it("accepts identifiers, numerals, and arbitrary printable symbols", () => {
    for (const name of ["socrates", "42", "/tools/calc", "hello world", "a\"b"]) {
      expect(isConstantName(name)).toBe(true);
    }
  });

  it("rejects empty, reserved, and control-character names", () => {
    expect(isConstantName("")).toBe(false);
    expect(isConstantName("forall")).toBe(false);
    expect(isConstantName("a\nb")).toBe(false);
    expect(isConstantName("a\tb")).toBe(false);
    expect(isConstantName("a\u007fb")).toBe(false);
    expect(isConstantName("\u0000")).toBe(false);
  });
});

describe("needsConstantQuotes", () => {
  it("is false for identifiers and numerals", () => {
    expect(needsConstantQuotes("socrates")).toBe(false);
    expect(needsConstantQuotes("42")).toBe(false);
  });

  it("is true for other symbols, including reserved words", () => {
    expect(needsConstantQuotes("/tools/calc")).toBe(true);
    expect(needsConstantQuotes("hello world")).toBe(true);
    expect(needsConstantQuotes("true")).toBe(true);
  });
});

describe("freshName", () => {
  it("appends 1 when the base is taken", () => {
    expect(freshName("x", new Set(["x"]))).toBe("x1");
  });

  it("returns base1 even when base itself is not in the avoid set", () => {
    expect(freshName("x", new Set())).toBe("x1");
  });

  it("replaces a trailing numeric suffix and skips used candidates", () => {
    expect(freshName("x1", new Set(["x1", "x2"]))).toBe("x3");
    expect(freshName("y", new Set(["y1", "y2", "y3"]))).toBe("y4");
  });

  it("keeps an all-digit base intact", () => {
    expect(freshName("123", new Set())).toBe("1231");
  });

  it("does not mutate the avoid set", () => {
    const avoid = new Set(["x1"]);
    freshName("x", avoid);
    expect([...avoid]).toEqual(["x1"]);
  });
});
