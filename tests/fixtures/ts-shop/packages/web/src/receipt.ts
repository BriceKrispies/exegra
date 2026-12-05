import { Cart } from "@shop/cart";
import { format } from "@shop/core/money.ts";
import { track } from "./vendor/analytics.ts";

export function receipt(cart: Cart): string {
  const total = cart.total();
  track("receipt", { total });
  return `Total: ${format(total)}`;
}
