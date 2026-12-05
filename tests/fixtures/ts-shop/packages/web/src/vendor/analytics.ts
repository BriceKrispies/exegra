// Hand-written, kept as is: the project lists it as foreign, so it is never lifted.
const queue: Array<[string, Record<string, unknown>]> = [];

export function track(event: string, data: Record<string, unknown>): void {
  queue.push([event, data]);
  if (queue.length > 20) queue.splice(0, queue.length - 20);
}
