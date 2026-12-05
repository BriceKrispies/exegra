// The remote catalogue: look a book up by ISBN over HTTP.
import type { Book } from "./model";

export class CatalogError extends Error {
  constructor(
    message: string,
    readonly status: number,
  ) {
    super(message);
    this.name = "CatalogError";
  }
}

export async function lookup(base: string, isbn: string): Promise<Book | null> {
  const url = new URL(`/books/${encodeURIComponent(isbn)}`, base);
  url.searchParams.set("format", "json");
  const res = await fetch(url.toString(), { headers: { accept: "application/json" } });
  if (res.status === 404) return null;
  if (!res.ok) {
    throw new CatalogError(`catalogue answered ${res.status}`, res.status);
  }
  const body = (await res.json()) as { title: string; author: string };
  return { id: isbn, title: body.title.trim(), author: body.author, copies: 1 };
}

export function parseIsbns(text: string): string[] {
  return text
    .split(",")
    .map((s) => s.trim())
    .filter((s) => s.length > 0);
}
