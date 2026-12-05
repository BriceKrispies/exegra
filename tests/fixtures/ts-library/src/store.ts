// Loans in the database, through the query builder.
import { and, type Database, eq, integer, table, text } from "mini-sql";
import type { Loan } from "./model";

export const loans = table<{ bookId: string; member: string; dueDay: number }>("loans", {
  bookId: text("book_id"),
  member: text("member"),
  dueDay: integer("due_day"),
});

export async function openLoans(db: Database, member: string) {
  return db.select(loans).where(eq(loans.columns.member, member)).limit(50).all();
}

export async function loanOf(db: Database, member: string, bookId: string) {
  const rows = await db
    .select(loans)
    .where(and(eq(loans.columns.member, member), eq(loans.columns.bookId, bookId)))
    .all();
  return rows[0] ?? null;
}

export async function record(db: Database, loan: Loan): Promise<void> {
  await db.insert(loans, { bookId: loan.bookId, member: loan.member, dueDay: loan.dueDay });
}
