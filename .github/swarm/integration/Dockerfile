ARG BASE_IMAGE
FROM ${BASE_IMAGE}

ENV DEBIAN_FRONTEND=noninteractive OPAMROOT=/opt/opam OPAMROOTISOK=1
RUN apt-get update && apt-get install --no-install-recommends -y \
      build-essential ca-certificates cmake curl git libgmp-dev libicu74 \
      libgssapi-krb5-2 libunwind8 ninja-build opam pkg-config python3 \
    && rm -rf /var/lib/apt/lists/*
RUN opam init --disable-sandboxing --bare --yes \
    && opam switch create fstar53 ocaml-base-compiler.5.3.0 --yes --jobs=4 \
    && opam install --switch=fstar53 ocamlfind zarith --yes --jobs=4 \
    && opam clean --all --yes && chmod -R a+rX /opt/opam
RUN curl --fail --silent --show-error --location \
      https://github.com/FStarLang/FStar/releases/download/v2026.10.25/fstar-v2026.10.25-Linux-x86_64.tar.gz -o /tmp/fstar.tar.gz \
    && echo 'a716153960545bc26b9d093f55614fedc716a202e4daa1665e5c63e4a2fb04e4  /tmp/fstar.tar.gz' | sha256sum --check \
    && mkdir /opt/fstar && tar -xzf /tmp/fstar.tar.gz -C /opt/fstar --strip-components=2 \
    && curl --fail --silent --show-error --location \
      https://github.com/PowerShell/PowerShell/releases/download/v7.7.0/powershell-7.7.0-linux-x64.tar.gz -o /tmp/pwsh.tar.gz \
    && echo 'c89d9c682d2c403dfe726f3df948e359675235a5bd6fab535776de69729ca0cb  /tmp/pwsh.tar.gz' | sha256sum --check \
    && mkdir /opt/pwsh && tar -xzf /tmp/pwsh.tar.gz -C /opt/pwsh && chmod a+rx /opt/pwsh/pwsh \
    && rm /tmp/fstar.tar.gz /tmp/pwsh.tar.gz
ENV PATH=/opt/opam/fstar53/bin:/opt/pwsh:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin \
    HOME=/tmp/pulse-home DOTNET_SYSTEM_GLOBALIZATION_INVARIANT=1 \
    DOTNET_SKIP_FIRST_TIME_EXPERIENCE=1 OPAM_SWITCH_PREFIX=/opt/opam/fstar53
