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
# A test holds the language page's tables to the operations and the interfaces there are.
COPY docs/language.md docs/
# And each language's image to the one its packages name.
COPY tools/lang-images.env tools/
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
    && LEAN_SYSROOT=/packed/lean /packed/bin/flow check examples/loan-approval.json --proofs examples/loan-approval.proofs.json \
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
RUN pip install --no-cache-dir "/src/service[test]" "httpx2>=2,<3"
COPY service/tests /src/service/tests
RUN cd /src/service && FLOW_EXAMPLES=/examples pytest -q -p no:cacheprovider
# The packed program emits each checked-in package again, byte for byte, with its binding in examples/bindings, and
# each package's own tests pass. Their expected answers are what Lean's evaluator gave. The shapes are emitted open: one of their guards calls a provided
# interface, and nothing proves the two guards apart.
# The test stage has FastAPI and the test client's HTTP library, so each API's tests run here and aren't skipped.
# The echo is then installed, and its command is run as a script: with its words on standard input, with them after
# the switches, and with none, which is a quiet handoff.
RUN set -e; python -c "import fastapi, httpx2"; \
    again() { name="$1"; shift; \
      flow emit "$@" --binding "/examples/bindings/$name.json" --out "/tmp/emitted/$name"; \
      diff -r "/tmp/emitted/$name" "/examples/emitted/$name"; \
      (cd "/tmp/emitted/$name" && python -B -m unittest discover -s tests && \
        if [ -f tests/test_api.py ]; then python -B -m unittest tests.test_api > /tmp/api.txt 2>&1 && ! grep -q skipped /tmp/api.txt; fi); }; \
    again fading-echo /examples/fading-echo.json echo-text --proofs /examples/fading-echo.proofs.json; \
    again shapes /examples/emitted/shapes.json json --allow-open; \
    again corpus-check /examples/corpus-check.json corpus-check; \
    again ops /examples/emitted/ops.json ops; \
    again order /examples/order.json order-total --proofs /examples/order.proofs.json; \
    again loan-approval /examples/loan-approval.json loan-approval --proofs /examples/loan-approval.proofs.json; \
    again label /examples/label.json label-file --proofs /examples/label.proofs.json; \
    again zones /examples/zones.json zones; \
    again zones-later /examples/zones.json zones; \
    pip install --no-cache-dir -q /tmp/emitted/fading-echo; \
    test "$(echo 'one two three' | fading-echo)" = "$(printf 'one two three\none two\none')"; \
    test "$(fading-echo one two three)" = "$(printf 'one two three\none two\none')"; \
    test -z "$(printf '' | fading-echo)"; \
    python -W ignore -c "from fastapi.testclient import TestClient; from fading_echo.api import app; c = TestClient(app); r = c.post('/echo-text', content=b'one two three', headers={'content-type': 'text/plain'}); assert (r.status_code, r.text) == (200, 'one two three\none two\none'), r.text; assert c.post('/echo-text', content=b'', headers={'content-type': 'text/plain'}).status_code == 204"; \
    touch /tested

FROM service
# Docker builds only what the last stage needs, so this is what makes a failing test stop the build.
COPY --from=tested /tested /usr/local/share/flow-tested
USER flow
EXPOSE 8000
HEALTHCHECK --interval=10s --timeout=3s CMD python -c "import urllib.request; urllib.request.urlopen('http://localhost:8000/health', timeout=2)"
ENTRYPOINT ["flow"]
