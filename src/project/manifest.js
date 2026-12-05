// The generation-gap manifest: one row per path the project tracks, with exactly one producer. A generated row
// (producer = the plugin id) records the hash of its source and of its spec files, so regen can tell which side
// changed; a hand or derived row records only the source hash: the spec refers to the file, never copies it.
//   <spec>/manifest.tsv   # exegra-manifest 1, then: path  producer  source  spec  markers
import fs from "node:fs";
import path from "node:path";

export const MANIFEST = "manifest.tsv";
const HEAD = "# exegra-manifest 1";
const COLS = "# path\tproducer\tsource\tspec\tmarkers";

/** @returns {{context: string|null, rows: Map<string, {path: string, producer: string, source: string, spec: string, markers: string}>}} */
export function readManifest(specDir) {
  const f = path.join(specDir, MANIFEST);
  const rows = new Map();
  if (!fs.existsSync(f)) return { context: null, rows };
  let context = null;
  for (const line of fs.readFileSync(f, "utf8").split("\n")) {
    if (!line) continue;
    if (line.startsWith("# context ")) context = line.slice(10).trim();
    if (line.startsWith("#")) continue;
    const [p, producer, source, spec, markers] = line.split("\t");
    rows.set(p, { path: p, producer, source, spec, markers });
  }
  return { context, rows };
}

export function writeManifest(specDir, context, rows) {
  const sorted = [...rows.values()].sort((a, b) => (a.path < b.path ? -1 : a.path > b.path ? 1 : 0));
  const text = [HEAD, `# context ${context}`, COLS, ...sorted.map((r) => [r.path, r.producer, r.source, r.spec ?? "-", r.markers ?? "-"].join("\t"))].join("\n");
  fs.mkdirSync(specDir, { recursive: true });
  fs.writeFileSync(path.join(specDir, MANIFEST), `${text}\n`);
}
