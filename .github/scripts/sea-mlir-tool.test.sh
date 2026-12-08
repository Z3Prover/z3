#!/usr/bin/env bash
set -euo pipefail

dir=$(mktemp -d)
cleanup() {
  if [[ -s "$dir/child.pid" ]]; then
    kill -KILL "$(cat "$dir/child.pid")" 2>/dev/null || true
  fi
  rm -f -- "$dir/sea" "$dir/.sea.unbounded" "$dir/child.pid" "$dir/timeout.log" "$dir/timeout"
  rmdir -- "$dir"
}
trap cleanup EXIT
if [[ "$(timeout --version)" != *"GNU coreutils"* ]]; then
  ln -s -- "$(command -v gnutimeout)" "$dir/timeout"
  export PATH="$dir:$PATH"
fi
[[ "$(timeout --version)" == *"GNU coreutils"* ]]
cp -- "$(dirname -- "$0")/sea-mlir-tool.sh" "$dir/sea"
chmod +x "$dir/sea"
cat > "$dir/.sea.unbounded" <<'SH'
#!/usr/bin/env bash
printf '%s\n' "$@"
exit 7
SH
chmod +x "$dir/.sea.unbounded"
status=0
output=$("$dir/sea" 'argument with spaces' '*literal*') || status=$?
test "$status" -eq 7
test "$output" = $'argument with spaces\n*literal*'

cat > "$dir/.sea.unbounded" <<'SH'
#!/usr/bin/env bash
trap '' TERM
sleep 600 &
printf '%s\n' "$!" > "$1"
wait
SH
started=$SECONDS
status=0
"$dir/sea" "$dir/child.pid" 2> "$dir/timeout.log" || status=$?
elapsed=$((SECONDS - started))
test "$status" -eq 137
test "$elapsed" -ge 59
test "$elapsed" -le 63
grep -q 'sending signal TERM' "$dir/timeout.log"
grep -q 'sending signal KILL' "$dir/timeout.log"
child=$(cat "$dir/child.pid")
if [[ -r "/proc/$child/status" ]]; then
  grep -q '^State:.*Z' "/proc/$child/status"
fi
printf 'Argument forwarding, exit status, and forced process-tree timeout passed (%ss).\n' "$elapsed"
