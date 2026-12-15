#!/usr/bin/env bash
# Shared setup for the isolated proof export and the external checks.
set -euo pipefail
ulimit -c 0
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
export RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-2}
unset LEAN_PATH LEAN_SYSROOT
tools=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$tools/../.." && pwd)
new=${KS_LEAN_436:-$(elan run leanprover/lean4:v4.36.0 lean --print-prefix)}
if [[ $("$new/bin/lean" --githash) != 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 ]]; then
  echo 'The replay requires the official Lean 4.36.0 release' >&2
  exit 1
fi
