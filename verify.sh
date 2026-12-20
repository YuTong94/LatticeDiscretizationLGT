#!/usr/bin/env bash
# Run in a checkout with the toolchain specified by lean-toolchain.
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1
cd "$(dirname "$0")"
lean --version

# Include every local module in the environment inspected by Audit.lean.
shopt -s globstar nullglob
modules=(KSRefinement/**/*.lean)
if (( ${#modules[@]} == 0 )); then
  echo "No Lean modules found" >&2
  exit 1
fi
imports=()
for source in "${modules[@]}"; do
  name=${source%.lean}
  imports+=("import ${name//\//.}")
done
if ! diff -u <(printf '%s\n' "${imports[@]}" | LC_ALL=C sort) \
             <(LC_ALL=C sort KSRefinement.lean); then
  echo "The root file must contain exactly one import per local module" >&2
  exit 1
fi
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' \
    KSRefinement.lean "${modules[@]}"; then
  echo "Found a placeholder or prohibited declaration in the library" >&2
  exit 1
else
  status=$?
  # grep returns 1 for a clean scan and 2 on an error.
  if (( status != 1 )); then
    exit "$status"
  fi
fi

lake build
lake env lean -DwarningAsError=true Audit.lean

# Recheck the compiled declarations in a fresh kernel environment.
lake env lean -DwarningAsError=true --run KernelReplay.lean

# Check the ordered trace, time boxes and three continuation arguments.
lake env lean -DwarningAsError=true RealTimeAudit.lean
