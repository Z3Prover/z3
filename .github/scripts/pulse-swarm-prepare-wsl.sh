#!/usr/bin/env bash
set -euo pipefail
unset GH_TOKEN GITHUB_TOKEN COPILOT_GITHUB_TOKEN
export DOTNET_SYSTEM_GLOBALIZATION_INVARIANT=1
export PATH="$HOME/bin:$PATH"
workspace=$1
source=$2
shift 2
[[ "$workspace" =~ ^/var/tmp/pulse-swarm-[1-9][0-9]*-[1-9][0-9]*-(qfbv|qfff|general|fstar-[1-4])-[a-zA-Z0-9]{8}$ ]]
test -d "$workspace" && test ! -L "$workspace"
test "$(uname -m)" = x86_64

fstar_sha=a716153960545bc26b9d093f55614fedc716a202e4daa1665e5c63e4a2fb04e4
pwsh_sha=c89d9c682d2c403dfe726f3df948e359675235a5bd6fab535776de69729ca0cb
tools="$workspace/tools"
mkdir -p "$tools/fstar" "$tools/pwsh"
if [[ ! -x "$tools/fstar/bin/fstar.exe" ]]; then
  curl --fail --silent --show-error --location --connect-timeout 30 --max-time 300 --retry 2 --retry-max-time 600 \
    https://github.com/FStarLang/FStar/releases/download/v2026.10.25/fstar-v2026.10.25-Linux-x86_64.tar.gz \
    --output "$tools/fstar.tar.gz"
  printf '%s  %s\n' "$fstar_sha" "$tools/fstar.tar.gz" | sha256sum --check
  tar -xzf "$tools/fstar.tar.gz" -C "$tools/fstar" --strip-components=2 --no-same-owner
fi
if [[ ! -x "$tools/pwsh/pwsh" ]]; then
  curl --fail --silent --show-error --location --connect-timeout 30 --max-time 300 --retry 2 --retry-max-time 600 \
    https://github.com/PowerShell/PowerShell/releases/download/v7.7.0/powershell-7.7.0-linux-x64.tar.gz \
    --output "$tools/pwsh.tar.gz"
  printf '%s  %s\n' "$pwsh_sha" "$tools/pwsh.tar.gz" | sha256sum --check
  tar -xzf "$tools/pwsh.tar.gz" -C "$tools/pwsh" --no-same-owner
  chmod u+x "$tools/pwsh/pwsh"
fi
printf 'FSTAR_SHA256=%s\nPOWERSHELL_SHA256=%s\n' "$fstar_sha" "$pwsh_sha"
"$tools/fstar/bin/fstar.exe" --version
"$tools/pwsh/pwsh" --version
if command -v ninja >/dev/null 2>&1; then
  export CMAKE_GENERATOR=Ninja
else
  command -v make >/dev/null
  export CMAKE_GENERATOR='Unix Makefiles'
fi
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0="$source"
exec opam exec --switch=fstar53 -- "$tools/pwsh/pwsh" -NoLogo -NoProfile -NonInteractive \
  -File "$source/fstar/tools/build_ocaml_checker.ps1" "$@"
