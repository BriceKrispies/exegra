import assert from "node:assert/strict";
import { test } from "node:test";
import { format } from "../src/money.ts";
import { apply, label, shipping } from "../src/pricing.ts";

test("percent discount", () => assert.equal(apply(1000, { kind: "percent", value: 10 }), 900));
test("fixed discount never goes negative", () =>
  assert.equal(apply(300, { kind: "fixed", value: 500 }), 0));
test("free shipping from 50", () => assert.equal(shipping(5000), 0));
test("shipping under 50", () => assert.equal(shipping(4999), 450));
test("format", () => assert.equal(format(1234), "12.34 EUR"));
test("label", () =>
  assert.equal(label({ sku: "a", name: "Mug", price: 1, tags: ["blue", "big"] }), "Mug (blue +1)"));
