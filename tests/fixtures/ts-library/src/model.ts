// The lending library's records and the pure rules over them.

export type BookId = string;

export interface Book {
  id: BookId;
  title: string;
  author: string;
  copies: number;
  tags?: string[];
}

export type Loan = { bookId: BookId; member: string; dueDay: number; returned: boolean };

export const MAX_LOANS = 5;

export const GRACE_DAYS = 2 as const;

/** Books with at least one copy left on the shelf. */
export function available(books: Book[], loans: Loan[]): Book[] {
  return books.filter(
    (b) => b.copies > loans.filter((l) => l.bookId === b.id && !l.returned).length,
  );
}

export const lateFee = (loan: Loan, today: number): number => {
  const overdue = today - loan.dueDay - GRACE_DAYS;
  return overdue > 0 ? overdue * 0.25 : 0;
};

export function totalFees(loans: Loan[], today: number): number {
  let sum = 0;
  for (const loan of loans) {
    if (loan.returned) continue;
    sum += lateFee(loan, today);
  }
  return sum;
}

export function describe({ title, author, tags = [] }: Book): string {
  const [first, ...rest] = tags;
  const label = first ? ` [${first}${rest.length ? ` +${rest.length}` : ""}]` : "";
  return `${title} by ${author}${label}`;
}

export function canBorrow(member: string, loans: Loan[]): boolean {
  const open = loans.filter((l) => l.member === member && !l.returned);
  if (open.length >= MAX_LOANS) {
    return false;
  }
  return true;
}

export function byAuthor(books: Book[]): Map<string, Book[]> {
  const out = new Map<string, Book[]>();
  for (const b of books) {
    const list = out.get(b.author) ?? [];
    list.push(b);
    out.set(b.author, list);
  }
  return out;
}

export function firstTag(book: Book | undefined): string | undefined {
  return book?.tags?.[0];
}
