// Paged reads for exports: a cursor over unpaid orders, and the filter that defines them.
import { and, eq, gte, sql } from "drizzle-orm";
import type { PgAsyncDatabase } from "drizzle-orm";
import { orders } from "./schema";

export async function unpaidSince(db: PgAsyncDatabase, customerId: string, since: Date) {
  return db
    .select({ id: orders.id })
    .from(orders)
    .where(
      and(
        eq(orders.customerId, customerId),
        gte(orders.placedAt, since),
        sql`${orders.note} ->> 'channel' is not null`,
        // A refunded order was paid back, so it is not unpaid.
        sql`not exists (select 1 from "shop"."refunds" as refund
          where refund.order_id = ${orders.id}
            and refund.customer_id = ${orders.customerId})`,
      ),
    );
}

export async function* eachPage(
  read: (cursor: string | undefined) => Promise<Array<{ id: string }>>,
  options: { strict?: boolean } = {},
): AsyncGenerator<Array<{ id: string }>> {
  let cursor: string | undefined;
  for (;;) {
    const rows = await read(cursor);
    if (rows.length === 0) {
      return;
    }
    yield rows;
    const next = rows.at(-1)?.id ?? "";
    if (next === cursor) {
      // A strict read must not take a stalled cursor for the end of the table.
      if (options.strict === true) {
        throw new Error("the page cursor stalled");
      }
      return;
    }
    cursor = next;
  }
}
