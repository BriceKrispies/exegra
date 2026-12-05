# Compact IR storage

`src/core/ir-compact.js` is the storage encoding for Spec IR modules ([spec-ir.md](spec-ir.md)).
A stored `.ir.json` file is either canonical JSON (sorted keys, two-space indent) or this compact form.
Readers accept both. The TypeScript plugin writes the compact form unless it is given `--encoding canonical`.

The encoding is lossless: `decodeIr(encodeIr(m))` deep-equals `m` with its keys sorted, and
re-encoding that result gives the same text. It is still plain JSON, so it diffs in git with no
extra tooling.

## Why

Canonical JSON grows faster than the source it describes, for two reasons:

- **Indentation.** Every line is indented by its nesting depth. A builder chain of n calls nests
  n levels deep, so the chain's lines cost O(n²) bytes of spaces. On a 240k-line TypeScript
  monorepo, 93% of the canonical bytes were indentation. One 3.8k-line file was 78 MB canonical
  and 1.6 MB minified, with lines indented by up to 948 spaces.
- **Restated types.** An inferred type, such as a framework's builder type or an ORM's table type,
  is written out in full at every use site, each time with fresh member uids. Even minified, types
  were 68-90% of the largest modules.

## The form

```
{"format":"exegra-ir-compact/1",
"module":{"dialects":{},"imports":[],"ir":"1.2.0","path":"src/shop","uid":"u-…"},
"decls":[
{"kind":"fn","params":[{"ty":"^3f2a…:9c1d…e40b…","uid":"u-…"}],…},
…
],
"nodes":{
"a81c…":{"args":[{"ref":"u-…"}],"attrs":{"field":"u-…"},"op":"core.get"},
…
},
"types":{
"3f2a…":{"fields":[{"ty":{"k":"uuid"},"uid":"^"},{"ty":"^77b0…","uid":"^"},…],"k":"record"},
…
}}
```

- **Type table.** Any object with a string `k` is a type. If its shape is longer than 24
  characters, it is stored once in `types`. Every uid inside the shape is cut out as a hole `"^"`.
  A use site is the string `"^<key>:<fillers>"`: the 12 hex digits of each cut uid, in reading
  order. A type nested in a tabled type is a reference `"^<key>"` with no fillers, and its holes
  are filled from the outer list. A big inferred type therefore costs its member uids at each use,
  and nothing else.
- **Node table.** A subtree outside a type is tabled in `nodes` and replaced by `"^<key>"` if it
  occurs twice or more and is longer than 32 characters, or if it is longer than 4096 characters
  (which keeps lines short).
- **Keys** are the first 12 hex digits of a SHA-256 over the entry's content, with its children
  identified by their own keys. A key depends only on content, not on position, so an edit
  elsewhere never renames an entry.
- **Uids.** A recorded op uid equal to its derived uid (spec-ir.md 3.3: from the anchor's uid and
  the role path) is written as `0` and derived again on decode. Any other uid is kept.
- **Strings** that start with `^` get one more `^`, so they cannot be read as references.
- **Layout.** One declaration or table entry per line, with no other whitespace. Tables are in
  order of first reference, reading top down, so related entries sit together.

## Diffs

A one-line source edit changes the line of the statement's declaration or table entry, plus the
lines of any tabled ancestors whose key changes with it: O(depth of tabling), not O(file). If the
edit changes a type, the type's shape gets a new entry; uses of the old shape elsewhere keep their
lines. Tables are keyed by content and ordered by first use, so other entries do not move.

Keys are not shortened or tabled. In the corpus above they are about 30% of the compact bytes.
Single-letter keys would save roughly a tenth of the total, but every diff would then need a
decoder to read. The size targets are met without them.

## Commands

| Command | What it does |
|---|---|
| `exegra ir encode <file\|dir> [--out <file\|dir>]` | Writes the compact form of each `.ir.json` (either encoding in). A directory is encoded tree for tree and needs `--out`. Each module is decoded again and compared before it is written. |
| `exegra ir decode <file\|dir> [--out <file\|dir>]` | Writes canonical text. One file without `--out` prints it: the pretty view. |
| `exegra ir stats <file\|dir> [--root <src-dir>] [--max-ir-bytes <n>] [--rows <file>]` | Canonical, minified and compact bytes, with where the minified bytes go (types, uids, keys). With `--root`, compact bytes per non-blank source line. Exits 1 if a module's compact form is over `--max-ir-bytes` (default 2,000,000; 0 turns the check off). |

`exegra ts lift` takes `--encoding compact|canonical` and `--max-ir-bytes`. Its result line
carries `ir: {bytes, lines, bytesPerLine, worst, oversized}`, and it exits 1 when a module is
over the threshold. `exegra ts census` adds `irBytes` and `irBytesPerLine` to each row, the same
`ir` report to its result line, and a stored-IR line to its summary. `ts lower` reads either
encoding.

## Measured

On a TypeScript monorepo of 979 modules (240k lines), all 979 decode to modules that deep-equal
the originals:

| | canonical | minified | compact |
|---|---|---|---|
| total | 1,056 MB | 76.5 MB | 40.3 MB |
| largest module | 78.1 MB | 1.59 MB | 0.73 MB |
| bytes per source line | about 4,400 | about 320 | about 170 |

Of the compact bytes, about 6.6 MB are type fillers (member uids at use sites) and 5.5 MB are
other literal uids. Most of those uids are copies that a lifter mints so that member uids stay
unique per use site. A lifter that shares member uids across uses of one type would remove most
of the filler bytes.
