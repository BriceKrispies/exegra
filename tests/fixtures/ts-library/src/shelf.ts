// A shelf of copies: a class with state, and generators over it.
import type { Book, BookId } from "./model";

export class Shelf {
  private readonly counts = new Map<BookId, number>();

  constructor(readonly name: string) {}

  add(book: Book): void {
    this.counts.set(book.id, (this.counts.get(book.id) ?? 0) + book.copies);
  }

  take(id: BookId): boolean {
    const n = this.counts.get(id) ?? 0;
    if (n === 0) return false;
    this.counts.set(id, n - 1);
    return true;
  }

  count(id: BookId): number {
    return this.counts.get(id) ?? 0;
  }
}

export function* pages(items: string[], size: number): Generator<string[]> {
  for (let i = 0; i < items.length; i += size) {
    yield items.slice(i, i + size);
  }
}

export function* labels(books: Book[]) {
  for (const { id, title } of books) {
    yield `${id}: ${title}`;
  }
}
