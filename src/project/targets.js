// Target plugins the project drivers can call, by the id a project config names. Each module exports the target
// interface of docs/project-drivers.md: id, version(), specFiles(file) and open(project) -> session.
const TARGETS = { ts: "../plugins/typescript/target.js" };

export async function loadTarget(id) {
  const at = TARGETS[id];
  if (!at) throw Object.assign(new Error(`unknown plugin ${id}; known: ${Object.keys(TARGETS).join(", ")}`), { usage: true });
  return import(at);
}
