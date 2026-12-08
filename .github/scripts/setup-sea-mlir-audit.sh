#!/usr/bin/env bash
set -euo pipefail

root=${SEA_MLIR_ROOT:-/tmp/gh-aw/sea-mlir}
evidence=${SEA_MLIR_EVIDENCE:-/tmp/gh-aw/agent/sea-mlir-toolchain}
archive="$RUNNER_TEMP/sea-mlir-bundle-0.9.1.tar.gz"
mkdir -p "$root" "$evidence"
curl --fail --location --retry 3 \
  https://github.com/seahorn/sea-mlir/releases/download/v0.9.1/sea-mlir-bundle-0.9.1-linux-x86_64.tar.gz \
  --output "$archive"
printf '%s  %s\n' \
  2e1d2bb3ff88fc8510f94642e0f2abbe626e1fddf5f27832e4d5312855fea94a \
  "$archive" | sha256sum --check | tee "$evidence/archive-check.txt"
tar -xzf "$archive" -C "$root" --strip-components=1
for tool in sea-vc sea-run sea-opt; do
  "$root/bin/$tool" --version
done | tee "$evidence/versions.txt"
grep -q 'sea-mlir 0.9.1' "$evidence/versions.txt"
test -x "$root/bin/sea"
test -x "$root/bin/seahorn"
cp "$root/RELEASE-MANIFEST.json" "$evidence/RELEASE-MANIFEST.json"
"$root/bin/sea-vc" --agent > "$evidence/sea-vc-agent.txt"
"$root/bin/sea-vc" --agent=status > "$evidence/sea-vc-status.txt"

cat > "$evidence/SmokeGood.mlir" <<'MLIR'
sea.program @main {
  %x = sea.nondet "x" [0] : i32
  %ten = sea.const 10 : i32
  %guard = sea.icmp ult, %x, %ten : i32
  sea.assume %guard
  %y = sea.add %x, %x : i32
  %bound = sea.const 20 : i32
  %ok = sea.icmp ult, %y, %bound : i32
  sea.assert %ok
  sea.halt
}
MLIR
sed 's/sea.const 20/sea.const 18/' "$evidence/SmokeGood.mlir" > "$evidence/SmokeBad.mlir"
for solver in z3 bitwuzla; do
  timeout 45 "$root/bin/sea-vc" "$evidence/SmokeGood.mlir" \
    --solver="$solver" --timeout=30 --mem-limit=4 > "$evidence/good-$solver.log" 2>&1
  grep -qx 'result: unsat' "$evidence/good-$solver.log"
  timeout 45 "$root/bin/sea-vc" "$evidence/SmokeBad.mlir" \
    --solver="$solver" --timeout=30 --mem-limit=4 > "$evidence/bad-$solver.log" 2>&1
  grep -qx 'result: sat' "$evidence/bad-$solver.log"
  grep -qx 'replay: assert-failed' "$evidence/bad-$solver.log"
  grep -q '^validate: .*mismatches=0' "$evidence/bad-$solver.log"
done
timeout 30 "$root/bin/sea-run" "$evidence/SmokeGood.mlir" --input=0=5 \
  > "$evidence/interpreter.log" 2>&1
grep -qx 'status: halted' "$evidence/interpreter.log"
bash .github/scripts/check-sea-mlir-audit.sh "$evidence/host-source-smoke"
printf 'Pinned sea-mlir smoke checks passed with z3 and Bitwuzla.\n'
