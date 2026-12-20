#!/usr/bin/env bash
# Run from any directory after the pinned build.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
manifest="$work/library.tsv"
audit=(lake env lean -DwarningAsError=true --run paper/Declarations.lean)

"${audit[@]}" "$manifest"
python3 paper/check.py "$manifest" "$@"
python3 paper/test_check.py "$manifest"

# Check that a valid Lean proof from the optional argument is rejected.
cp paper/statements.tsv "$work/optional.tsv"
printf '\ncontrol\tChecked\tNegative control\tKS.Response.q1\n' >> "$work/optional.tsv"
if "${audit[@]}" "$work/invalid.tsv" "$work/optional.tsv" > "$work/control.log" 2>&1; then
  echo "The audit accepted a citation from the archived response argument" >&2
  exit 1
fi
if ! grep -qF 'Unexpected dependency on Section 11 at' "$work/control.log"; then
  cat "$work/control.log" >&2
  exit 1
fi
echo "Archived Section 11 control passed."
