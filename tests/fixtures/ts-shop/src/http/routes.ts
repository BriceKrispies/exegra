// The shop's HTTP surface: a catalogue anyone can read and orders behind a session.
import type { PgAsyncDatabase } from "drizzle-orm";
import { Elysia, t } from "elysia";
import { findCustomer, markPaid, openOrders, placeOrder, searchProducts } from "../db/queries";

const OrderLine = t.Object({
  productId: t.String({ format: "uuid" }),
  quantity: t.Integer({ minimum: 1 }),
});

export const createShopModule = (db: PgAsyncDatabase) =>
  new Elysia({ name: "module.shop", prefix: "/shop" })
    .get(
      "/products",
      ({ query }) => searchProducts(db, query.term ?? "", Number(query.page ?? 0)),
      {
        query: t.Object({ term: t.Optional(t.String()), page: t.Optional(t.String()) }),
        detail: { summary: "Search the catalogue", tags: ["catalogue"] },
      },
    )
    .group("/orders", (app) =>
      app
        .guard({ requireSession: true }, (guarded) =>
          guarded
            .get(
              "/open/:customerId",
              ({ params }) => openOrders(db, params.customerId, new Date(0)),
              {
                params: t.Object({ customerId: t.String({ format: "uuid" }) }),
              },
            )
            .post(
              "/",
              async ({ body, set }) => {
                const customer = await findCustomer(db, body.email);
                if (!customer) {
                  set.status = 404;
                  return { error: "unknown customer" };
                }
                return { id: await placeOrder(db, customer.id, body.lines) };
              },
              {
                body: t.Object({ email: t.String(), lines: t.Array(OrderLine, { minItems: 1 }) }),
                response: {
                  200: t.Object({ id: t.String() }),
                  404: t.Object({ error: t.String() }),
                },
              },
            ),
        )
        .patch("/paid", (context) => markPaid(db, context.body.ids), {
          body: t.Object({ ids: t.Array(t.String()) }),
          requireService: true,
        }),
    );
