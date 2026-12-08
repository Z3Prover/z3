#!/usr/bin/env bash
set -euo pipefail

root=${SEA_MLIR_ROOT:-/tmp/gh-aw/sea-mlir}
evidence=${1:?Pass a fresh smoke evidence directory}
context=host
if [[ "${2:-}" == --require-container ]]; then
  if [[ ! -f /.dockerenv ]]; then
    printf 'Expected an agent container; a host smoke check is insufficient.\n' >&2
    exit 1
  fi
  context=agent-container
fi
mkdir -p "$evidence"
rm -f "$evidence/readiness.json"
smoke_failed() {
  local status=$?
  printf 'Source smoke check failed (exit %s).\n' "$status" >&2
  tail -n 40 "$evidence"/*.log >&2
  exit "$status"
}
trap smoke_failed ERR
{
  printf 'context: %s\n' "$context"
  command -v clang-18 clang++-18 python3 timeout
  clang-18 --version
  clang++-18 --version
  "$root/bin/seahorn" --version
  "$root/bin/sea-vc" --version
} > "$evidence/versions.log" 2>&1

for language in c cpp; do
  if [[ "$language" == c ]]; then
    cat > "$evidence/Good.c" <<'C'
#include "seahorn/seahorn.h"
extern unsigned audit_input(void);
unsigned twice(unsigned x) { return x + x; }
int main(void) {
  unsigned x = audit_input();
  assume(x < 10);
  sassert(twice(x) < 20);
  return 0;
}
C
  else
    cat > "$evidence/Good.cpp" <<'CPP'
#include "seahorn/seahorn.h"
extern "C" unsigned audit_input(void);
struct Audit {
  static unsigned twice(unsigned x) { return x + x; }
};
int main() {
  unsigned x = audit_input();
  assume(x < 10);
  sassert(Audit::twice(x) < 20);
  return 0;
}
CPP
  fi
  sed 's/< 20/< 18/' "$evidence/Good.$language" > "$evidence/Bad.$language"
  for variant in Good Bad; do
    stem="$evidence/$variant-$language"
    timeout 90 "$root/bin/sea" yama -y sea-mlir-export -m64 \
      --horn-sea-mlir-out="$stem.mlir" "$evidence/$variant.$language" \
      > "$stem-export.log" 2>&1
    grep -q 'sea.nondet' "$stem.mlir"
    grep -q 'sea.assert' "$stem.mlir"
    for solver in z3 bitwuzla; do
      timeout 60 "$root/bin/sea-vc" "$stem.mlir" --lower \
        --solver="$solver" --timeout=30 --mem-limit=4 > "$stem-$solver.log" 2>&1
      if [[ "$variant" == Good ]]; then
        grep -qx 'result: unsat' "$stem-$solver.log"
      else
        grep -qx 'result: sat' "$stem-$solver.log"
        grep -qx 'replay: assert-failed' "$stem-$solver.log"
        grep -q '^validate: .*mismatches=0' "$stem-$solver.log"
      fi
    done
  done
done
printf '{"status":"passed","context":"%s","languages":["c","cpp"],"solvers":["z3","bitwuzla"]}\n' \
  "$context" > "$evidence/readiness.json"
printf 'C/C++ -> Clang 18 -> SeaHorn -> sea-mlir checks passed (%s).\n' "$context"
