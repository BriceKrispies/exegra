// Time for the library: today's day number and a reminder timer.

const DAY_MS = 24 * 60 * 60 * 1000;

export function today(): number {
  return Math.floor(Date.now() / DAY_MS);
}

export function dayOf(iso: string): number {
  return Math.floor(new Date(iso).getTime() / DAY_MS);
}

export function isoDay(day: number): string {
  return new Date(day * DAY_MS).toISOString().slice(0, 10);
}

export function remindLater(send: () => void, minutes: number): () => void {
  const handle = setTimeout(() => {
    send();
  }, minutes * 60_000);
  return () => clearTimeout(handle);
}
