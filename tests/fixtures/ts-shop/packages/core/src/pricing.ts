import { type Cents, cents } from "./money.ts";

export interface Product {
  sku: string;
  name: string;
  price: Cents;
  tags: string[];
}

export type Discount = { kind: "percent"; value: number } | { kind: "fixed"; value: Cents };

export function apply(price: Cents, discount: Discount | undefined): Cents {
  if (!discount) return price;
  if (discount.kind === "percent") {
    return Math.max(0, price - Math.round((price * discount.value) / 100));
  }
  return Math.max(0, price - discount.value);
}

export const shipping = (total: Cents): Cents => (total >= cents(50) ? 0 : cents(4.5));

export function label({ name, tags }: Product): string {
  const [first, ...rest] = tags;
  return first ? `${name} (${first}${rest.length ? ` +${rest.length}` : ""})` : name;
}
