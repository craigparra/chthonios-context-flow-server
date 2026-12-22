# chthonios-context-flow-server

The flow language and its checker, for [Proved Flows](../chthonios-session-work/docs/superpowers/specs/2026-12-22-proved-flows-design.md).
A flow is a program written as a graph: each node is a function with a strict input and output, and each edge is a
rule that says when to go on. This repository defines what a flow means, in Lean 4, and checks one.

It is step 1 of six. It reads flows from a file. It doesn't talk to Chthonios yet.

## Build and run

You need Docker. Lean itself isn't needed on your machine.

```bash
docker build -t chthonios/context-flow-server:local .
docker run --rm chthonios/context-flow-server:local
```

The build compiles the program, runs the tests, and stops if any fails. The second command prints the usage.

## Work on it

`./dev.sh` runs a command in the build container with this folder mounted, and keeps the build cache between runs:

```bash
./dev.sh lake test
```

To use Lean directly, install [elan](https://github.com/leanprover/elan). It reads `lean-toolchain` and fetches the
right version, which is Lean 4.37.1.

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
lake test
```

## Decisions

Recorded as they are made.

- The program depends on Lean's own library and nothing else.
