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
COPY lakefile.toml lake-manifest.json audit.sh Flow.lean Main.lean ./
COPY Flow Flow
COPY Tests Tests
COPY examples examples
RUN lake build flow tests
RUN lake test
RUN ./audit.sh

FROM python:3.12-slim AS service
COPY --from=build /src/.lake/build/bin/flow /usr/local/bin/flow
COPY examples /examples
COPY service/pyproject.toml /src/service/
COPY service/flow_service /src/service/flow_service
RUN pip install --no-cache-dir /src/service && useradd --system --uid 10001 flow
ENV CHTHONIOS_BASE=http://chthonios:8080/iac FLOW_DEBOUNCE_SECONDS=2

FROM service AS tested
RUN pip install --no-cache-dir "/src/service[test]"
COPY service/tests /src/service/tests
RUN cd /src/service && FLOW_EXAMPLES=/examples pytest -q -p no:cacheprovider && touch /tested

FROM service
# Docker builds only what the last stage needs, so this is what makes a failing test stop the build.
COPY --from=tested /tested /usr/local/share/flow-tested
USER flow
EXPOSE 8000
HEALTHCHECK --interval=10s --timeout=3s CMD python -c "import urllib.request; urllib.request.urlopen('http://localhost:8000/health', timeout=2)"
ENTRYPOINT ["flow"]
