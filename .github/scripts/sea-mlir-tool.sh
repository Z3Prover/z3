#!/usr/bin/env bash
set -euo pipefail

tool=$(basename -- "$0")
exec timeout --verbose --kill-after=1s 59s \
  "$(dirname -- "$0")/.$tool.unbounded" "$@"
