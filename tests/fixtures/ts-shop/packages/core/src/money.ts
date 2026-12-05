// Amounts are whole cents, so sums never round.

export type Cents = number;

export const CURRENCY = "EUR";

export function cents(units: number): Cents {
  return Math.round(units * 100);
}

export function format(amount: Cents): string {
  const sign = amount < 0 ? "-" : "";
  const abs = Math.abs(amount);
  return `${sign}${Math.floor(abs / 100)}.${String(abs % 100).padStart(2, "0")} ${CURRENCY}`;
}
