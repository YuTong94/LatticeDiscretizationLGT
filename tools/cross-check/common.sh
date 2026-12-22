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
toolchain=$(cd "$repo" && lean --print-prefix)
if [[ $("$toolchain/bin/lean" --githash) != 6be762c4573d467cf3159beda61a8e74cc269a36 ]]; then
  echo 'The proof tools require the pinned Lean 4.37.1 release' >&2
  exit 1
fi
export PATH="$toolchain/bin:$PATH"
