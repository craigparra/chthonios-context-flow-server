# Builds the flow program, runs its tests, and leaves an image whose entry point is `flow`.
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
COPY . .
RUN lake build flow tests
RUN lake test
RUN ./audit.sh

FROM ubuntu:24.04
COPY --from=build /src/.lake/build/bin/flow /usr/local/bin/flow
COPY examples /examples
ENTRYPOINT ["flow"]
