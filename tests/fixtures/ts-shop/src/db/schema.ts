// The shop's tables: customers, products, orders and their lines.
import { sql } from "drizzle-orm";
import {
  boolean,
  check,
  foreignKey,
  index,
  integer,
  jsonb,
  numeric,
  pgEnum,
  pgSchema,
  pgTable,
  primaryKey,
  text,
  timestamp,
  uniqueIndex,
  uuid,
} from "drizzle-orm/pg-core";

export const ORDER_STATES = ["open", "paid", "shipped", "cancelled"] as const;

export const shopSchema = pgSchema("shop");

export const orderState = shopSchema.enum("order_state", ORDER_STATES);

export const currency = pgEnum("currency", ["eur", "usd"]);

export const customers = pgTable(
  "customers",
  {
    id: uuid("id").defaultRandom().primaryKey(),
    email: text("email").notNull(),
    name: text("name").notNull(),
    vip: boolean("vip").notNull().default(false),
    createdAt: timestamp("created_at", { withTimezone: true }).notNull().defaultNow(),
  },
  (table) => [uniqueIndex("customers_email_unique").on(table.email)],
);

export const products = shopSchema.table(
  "products",
  {
    id: uuid("id").defaultRandom().primaryKey(),
    sku: text("sku").notNull(),
    title: text("title").notNull(),
    price: numeric("price", { precision: 10, scale: 2 }).notNull(),
    currency: currency("currency").notNull(),
    tags: text("tags").array(),
    attributes: jsonb("attributes").$type<Record<string, string>>(),
  },
  (table) => [
    uniqueIndex("products_sku_unique").on(table.sku),
    check("products_price_positive", sql`${table.price} > 0`),
  ],
);

export const orders = shopSchema.table(
  "orders",
  {
    id: uuid("id").defaultRandom().primaryKey(),
    customerId: uuid("customer_id")
      .notNull()
      .references(() => customers.id, { name: "orders_customer_fk", onDelete: "restrict" }),
    state: orderState("state").notNull().default("open"),
    placedAt: timestamp("placed_at", { withTimezone: true }).notNull().defaultNow(),
    note: text("note"),
  },
  (table) => [
    index("orders_customer_placed_idx").on(table.customerId, table.placedAt.desc()),
    index("orders_open_idx").on(table.placedAt).where(sql`${table.state} = 'open'`),
  ],
);

export const orderLines = shopSchema.table.withRLS(
  "order_lines",
  {
    orderId: uuid("order_id").notNull(),
    productId: uuid("product_id").notNull(),
    quantity: integer("quantity").notNull(),
  },
  (table) => [
    primaryKey({ name: "order_lines_pk", columns: [table.orderId, table.productId] }),
    foreignKey({
      name: "order_lines_order_fk",
      columns: [table.orderId],
      foreignColumns: [orders.id],
    }).onDelete("cascade"),
    foreignKey({
      name: "order_lines_product_fk",
      columns: [table.productId],
      foreignColumns: [products.id],
    }),
    check("order_lines_quantity_positive", sql`${table.quantity} > 0`),
  ],
);
