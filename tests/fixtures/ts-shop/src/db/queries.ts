// Reads and writes over the shop's tables, through the query builder.
import { and, count, desc, eq, gte, ilike, inArray, isNull } from "drizzle-orm";
import type { PgAsyncDatabase } from "drizzle-orm";
import { customers, orderLines, orders, products } from "./schema";

export async function findCustomer(db: PgAsyncDatabase, email: string) {
  const rows = await db.select().from(customers).where(eq(customers.email, email)).limit(1);
  return rows[0] ?? null;
}

export async function searchProducts(db: PgAsyncDatabase, term: string, page: number) {
  return db
    .select({ id: products.id, title: products.title, price: products.price })
    .from(products)
    .where(ilike(products.title, `%${term}%`))
    .orderBy(desc(products.price))
    .limit(20)
    .offset(page * 20);
}

export async function openOrders(db: PgAsyncDatabase, customerId: string, since: Date) {
  return db
    .select({ id: orders.id, placedAt: orders.placedAt, lines: count(orderLines.productId) })
    .from(orders)
    .leftJoin(orderLines, eq(orderLines.orderId, orders.id))
    .where(
      and(
        eq(orders.customerId, customerId),
        eq(orders.state, "open"),
        gte(orders.placedAt, since),
        isNull(orders.note),
      ),
    )
    .groupBy(orders.id);
}

export async function placeOrder(
  db: PgAsyncDatabase,
  customerId: string,
  lines: Array<{ productId: string; quantity: number }>,
) {
  return db.transaction(async (tx) => {
    const [order] = await tx.insert(orders).values({ customerId }).returning({ id: orders.id });
    await tx.insert(orderLines).values(lines.map((l) => ({ orderId: order.id, ...l })));
    return order.id;
  });
}

export async function markPaid(db: PgAsyncDatabase, orderIds: string[]) {
  return db
    .update(orders)
    .set({ state: "paid" })
    .where(inArray(orders.id, orderIds))
    .returning({ id: orders.id });
}

export async function upsertCustomer(db: PgAsyncDatabase, email: string, name: string) {
  await db
    .insert(customers)
    .values({ email, name })
    .onConflictDoUpdate({ target: customers.email, set: { name } });
}

export async function* productPages(db: PgAsyncDatabase, pageSize = 50) {
  for (let page = 0; ; page++) {
    const rows = await db
      .select()
      .from(products)
      .limit(pageSize)
      .offset(page * pageSize);
    if (rows.length === 0) {
      return;
    }
    yield rows;
  }
}

export async function forgetCustomer(db: PgAsyncDatabase, id: string) {
  await db.delete(customers).where(eq(customers.id, id));
}
