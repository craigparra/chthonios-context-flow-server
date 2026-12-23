# Builds the flow program and the service around it, and runs the tests of both. The image's entry point is `flow`.
# Compose runs the service instead, with uvicorn.
FROM ubuntu:24.04 AS toolchain
RUN apt-get update && apt-get install -y --no-install-recommends curl git ca-certificates \
    && rm -rf /var/lib/apt/lists/*
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /src
COPY lean-toolchain .
RUN lean --version

FROM toolchain AS build
# Only what Lean reads, so that a change to the service doesn't build the theorems again.
COPY lakefile.toml lake-manifest.json audit.sh Flow.lean Prove.lean Emit.lean Main.lean ./
COPY Flow Flow
COPY Prove Prove
COPY Emit Emit
COPY Tests Tests
COPY examples examples
RUN lake build flow tests
# A test holds the README's table of operations to the operations there are.
COPY README.md ./
RUN lake test
RUN ./audit.sh

# What the program needs when it runs: itself, without its symbol table, and the compiled library that proofs are
# checked against. That is the modules `flow library` names, from Lean and from here, and nothing else of the toolchain.
FROM build AS packed
RUN apt-get update && apt-get install -y --no-install-recommends binutils && rm -rf /var/lib/apt/lists/*
RUN mkdir -p /packed/bin /packed/lean/lib/lean && strip -o /packed/bin/flow .lake/build/bin/flow \
    && lake env .lake/build/bin/flow library > /packed/modules.txt \
    && toolchain="$(lean --print-prefix)/lib/lean" \
    && while read -r module; do \
         path="$(echo "$module" | tr . /)"; \
         for part in olean olean.private olean.server; do \
           for from in "$toolchain" .lake/build/lib/lean; do \
             if [ -f "$from/$path.$part" ]; then \
               mkdir -p "/packed/lean/lib/lean/$(dirname "$path")" && cp "$from/$path.$part" "/packed/lean/lib/lean/$path.$part"; \
             fi; \
           done; \
         done; \
       done < /packed/modules.txt \
    && LEAN_SYSROOT=/packed/lean /packed/bin/flow check examples/fading-echo.json --proofs examples/fading-echo.proofs.json \
    && LEAN_SYSROOT=/packed/lean /packed/bin/flow check examples/order.json --proofs examples/order.proofs.json \
    && LEAN_SYSROOT=/packed/lean /packed/bin/flow check examples/label.json --proofs examples/label.proofs.json

FROM python:3.12-slim AS service
COPY --from=packed /packed/bin/flow /usr/local/bin/flow
COPY --from=packed /packed/lean /opt/lean
# Where the program finds the library that proofs are checked against.
ENV LEAN_SYSROOT=/opt/lean
COPY examples /examples
COPY service/pyproject.toml /src/service/
COPY service/flow_service /src/service/flow_service
RUN pip install --no-cache-dir /src/service && useradd --system --uid 10001 flow
ENV CHTHONIOS_BASE=http://chthonios:8080/iac FLOW_DEBOUNCE_SECONDS=2

FROM service AS tested
RUN pip install --no-cache-dir "/src/service[test]"
COPY service/tests /src/service/tests
RUN cd /src/service && FLOW_EXAMPLES=/examples pytest -q -p no:cacheprovider
# The packed program emits the echo's package again, byte for byte, and the package's own tests pass. Their expected
# answers are what Lean's evaluator gave.
RUN flow emit /examples/fading-echo.json echo-text --proofs /examples/fading-echo.proofs.json --out /tmp/emitted \
    && diff -r /tmp/emitted /examples/emitted/fading-echo \
    && (cd /tmp/emitted && python -B -m unittest discover -s tests) \
    && flow emit /examples/emitted/shapes.json json --out /tmp/shapes \
    && diff -r /tmp/shapes /examples/emitted/shapes \
    && (cd /tmp/shapes && python -B -m unittest discover -s tests) \
    && flow emit /examples/corpus-check.json corpus-check --out /tmp/corpus-check \
    && diff -r /tmp/corpus-check /examples/emitted/corpus-check \
    && (cd /tmp/corpus-check && python -B -m unittest discover -s tests) \
    && flow emit /examples/emitted/ops.json ops --out /tmp/ops \
    && diff -r /tmp/ops /examples/emitted/ops \
    && (cd /tmp/ops && python -B -m unittest discover -s tests) && touch /tested

FROM service
# Docker builds only what the last stage needs, so this is what makes a failing test stop the build.
COPY --from=tested /tested /usr/local/share/flow-tested
USER flow
EXPOSE 8000
HEALTHCHECK --interval=10s --timeout=3s CMD python -c "import urllib.request; urllib.request.urlopen('http://localhost:8000/health', timeout=2)"
ENTRYPOINT ["flow"]
