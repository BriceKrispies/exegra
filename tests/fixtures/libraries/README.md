Fixtures of model library imports (src/core/libraries.js, docs/model-libraries.md), read by
tests/core/libraries.test.js with a library reader over `libraries/` here:

- `libraries/counter/library.jsonc`: a sound library (version 1.2.0).
- `libraries/leaky/library.jsonc`: a library that refers outside itself and has an id outside its namespace.
- `libraries/headless/library.jsonc`: a library without its header.
- `libraries/nested/library.jsonc`: a library that imports another library.
- `libraries/peeker/library.jsonc`: a library whose guard reads a machine of the importer.
- `libraries/shrunk/library.jsonc` with `released.json`: version 1.1.0 drops an entity and changes an event payload
  that released version 1.0.0 declared.
- `accepted.jsonc`: imports counter, binds its element and its input event, and runs the library's machine
  beside its own in one scenario. Its component `value` shares its id with the counter machine's own variable
  `value`, which the library's expressions read: that must not count as a reference outside the library.
- `instances.jsonc`: two instances of counter with the aliases primary and replica, each bound to its own store and
  event, composing with the importer's client in one scenario.
- `refused/<rule>.jsonc` (or `<rule>~<variant>.jsonc`): one refused import per rule; the file name up to `~` is the
  diagnostic code it must produce.
