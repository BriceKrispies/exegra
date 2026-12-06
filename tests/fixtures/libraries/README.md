Fixtures of model library imports (src/core/libraries.js, docs/model-libraries.md), read by
tests/core/libraries.test.js with a library reader over `libraries/` here:

- `libraries/counter/library.jsonc`: a sound library (version 1.2.0).
- `libraries/leaky/library.jsonc`: a library that refers outside itself and has an id outside its namespace.
- `libraries/headless/library.jsonc`: a library without its header.
- `accepted.jsonc`: imports counter, binds its element and its input event, and runs the library's machine
  beside its own in one scenario.
- `refused/<rule>.jsonc`: one refused import per rule; the file name is the diagnostic code it must produce.
