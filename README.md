# chthonios-context-flow-server

**Write a program as a graph. Prove it does what it promises. Then get the code.**

A flow says what a program decides and in what order. This repository checks a flow with a real theorem prover,
[Lean 4](https://lean-lang.org), then writes it out as Python, JavaScript, Java or Rust, with a library, a command, an HTTP
API and the tests that hold them to the proof.

- **Proved, not sampled.** A promise is proved for every input, refuted with the input that breaks it, or reported as open.
  When there are too many inputs to try them all, only a proof that Lean's kernel accepts will do.
- **The same bytes every time.** No model writes the generated code. One flow, one binding and one version of the generator
  give one package, down to its digest.
- **Room for a model where you want one.** A flow can leave a step open. Someone, or a model, writes that step, and the
  package judges it by examples and by breaking it on purpose.

## Start

You need Docker. Check a loan policy: who is eligible, who is declined, and why.

```bash
docker run --rm chthonios/context-flow-server:unstable \
  check /examples/loan-approval.json --proofs /examples/loan-approval.proofs.json
```

The answer starts with this.

```text
flow loan-approval: sound
  proved   guards assess: for every out of case Eligible: exactly one of (out.amount <= Decimal "50000"), (Decimal "50000" < out.amount)
           by the proof every-loan-goes-one-way
```

`sound` means every promise in the flow is proved. This one says that each eligible loan goes exactly one way: approved, or
to a person when it's over 50,000. The next one says that every approval meets the policy, and that every refusal lists its
true reasons.

Now check a flow with a mistake in it.

```bash
docker run --rm chthonios/context-flow-server:unstable check /examples/broken/guards-gap.json
```

```text
  refuted  guards summarise-check: for every out of case Summary: exactly one of (0 < out.passed + out.failed), (out.passed + out.failed == 0)
           counterexample: {"in":{"name":""},"out":{"tag":"Summary","value":{"failed":0,"passed":-1}}}
```

Nobody wrote a test for minus one. The checker found it.

## Get the code

Write a proved flow out as a Python package, and run the tests it comes with. The last line needs Python 3.12.

```bash
docker run --rm -v "$PWD:/w" chthonios/context-flow-server:unstable \
  emit /examples/fading-echo.json echo-text --proofs /examples/fading-echo.proofs.json \
  --binding /examples/bindings/fading-echo.json --out /w/fading-echo
cd fading-echo && python3.12 -m unittest discover -s tests
```

The expected answers in those tests were worked out by Lean, not by the Python they test. The package has a command too:

```console
$ PYTHONPATH=src python3.12 -m fading_echo.cli one two three
one two three
one two
one
```

A *binding* chooses the language and what the package offers. These are the choices today.

| Language | Library | Command | HTTP API |
|----------|---------|---------|----------|
| [Python](docs/emit.md) | Standard library only | `argparse` | FastAPI |
| [JavaScript](docs/emit-js.md) | Node.js | `parseArgs` | Express or Hono |
| [Java](docs/emit-java.md) | Java 21 | picocli | Spring Boot |
| [Rust](docs/emit-rs.md) | Cargo | clap | axum |

[examples/emitted/](examples/emitted/) holds packages in all four, ready to read.

## How it works

```text
a flow          check           prove            emit
nodes and  ──>  is it well ──>  does it keep ──> a library, a command,
edges           formed?         its promises?    an API and their tests
                     └───────── Lean 4 ─────────┘
```

A node is a function with a strict input and output. An edge says when to go on, and with what. Only the Lean program reads
the flow language, so there is one meaning, and the language itself is proved: a well-formed flow always comes to rest, and
a well-typed expression always has a value. [The theorems](docs/theorems.md) says exactly what is proved, and what isn't.

It holds two things:

- **The program `flow`** checks, proves, runs, traces, judges and emits flows in a file.
- **The flow service** does the same for flows stored in [Chthonios](https://github.com/craigparra/chthonios), so agents and
  people can share them. It checks a flow each time it changes.

## Know the limits

- **A proof covers the flow, not the world.** When a step calls a database or a model, the proof assumes the answer keeps
  that step's promise. The generated code checks that it does while it runs.
- **`open` isn't `sound`.** It means nothing broke the promise and nothing proved it. An open flow isn't emitted unless you
  allow it.
- **It's pre-release.** The Chthonios repositories move together and changes break things, so use the newest of each.

## Documentation

| To | Read |
|----|------|
| Check, prove, run or trace a flow | [Check, prove and run a flow](docs/commands.md) |
| Write a flow | [The flow language](docs/language.md) |
| Generate code, or write a binding | [Emit a flow as software](docs/emit.md) |
| Check and emit flows stored in Chthonios | [The flow service](docs/service.md) |
| Run the service beside Chthonios | [Deployment](deploy/README.md) |
| See what is proved about the language | [The theorems](docs/theorems.md) |
| Add a language | [Emit a language](docs/emit-a-language.md) |
| Build and test this repository | [Work on it](docs/develop.md) |

## Related repositories

| Repository | Holds |
|------------|-------|
| [`chthonios`](https://github.com/craigparra/chthonios) | The server that stores flows and calls the service |
| [`chthonios-context`](https://github.com/craigparra/chthonios-context) | The context pack, with the kinds for flows and bindings |
| [`chthonios-context-agents`](https://github.com/craigparra/chthonios-context-agents) | The toolkit, whose `chth-ctx flow` writes, judges and delivers packages |
| [`chthonios-context-agents-server`](https://github.com/craigparra/chthonios-context-agents-server) | The agent server, which delivers packages and has a model write open steps |
| [`chthonios-context-praxes`](https://github.com/craigparra/chthonios-context-praxes) | The tasks people ask for, `delivery` and `bodies` among them |

## License

[MIT](LICENSE)
