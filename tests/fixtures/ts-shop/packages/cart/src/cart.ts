import type { Cents } from "@shop/core/money.ts";
import { apply, type Discount, type Product, shipping } from "@shop/core/pricing.ts";

export type Line = { product: Product; quantity: number };

export class Cart {
  private lines: Line[] = [];

  add(product: Product, quantity = 1): void {
    const line = this.lines.find((l) => l.product.sku === product.sku);
    if (line) line.quantity += quantity;
    else this.lines.push({ product, quantity });
  }

  subtotal(discount?: Discount): Cents {
    let sum = 0;
    for (const { product, quantity } of this.lines)
      sum += apply(product.price, discount) * quantity;
    return sum;
  }

  total(discount?: Discount): Cents {
    const sub = this.subtotal(discount);
    return sub + shipping(sub);
  }
}
