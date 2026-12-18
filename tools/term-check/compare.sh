#!/usr/bin/env bash
# Compare the saved NDJSON export to declarations imported from the pinned build.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../cross-check/common.sh"
if [[ $# != 1 ]]; then
  echo "Usage: $0 DIRECTORY-FROM-EXPORT" >&2
  exit 2
fi
archive=$(cd "$1" && pwd)
cd "$repo"
(cd "$archive" && sha256sum --check archive.sha256)
sha256sum --quiet --check "$archive/sources.sha256"
cmp "$archive/Strict.lean" "$tools/Strict.lean"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$here/Compare.lean" "$tools/Strict.lean" "$work/"
(
  cd "$work"
  lean -DwarningAsError=true -c Compare.c Compare.lean
  leanc -O2 -o compare Compare.c -lLeanExport

  ./compare root Init Nat.add_comm < "$archive/valid.jsonl"
  reject_change() {
    if ./compare root Init Nat.add_comm < "$1" > control.log 2>&1; then
      echo "Accepted a changed declaration in $1" >&2
      exit 1
    fi
    grep -F "Changed $2 at Nat.add_comm" control.log || { cat control.log >&2; exit 1; }
  }
  reject_change "$archive/invalid.jsonl" body

  # Validity alone cannot distinguish a proof from its beta-expansion.
  python3 "$here/expand.py" "$archive/valid.jsonl" "$work"
  for field in type value; do
    lean -DwarningAsError=true --run Strict.lean - Nat.add_comm < "$field.jsonl"
  done
  reject_change type.jsonl type
  reject_change value.jsonl body
  echo 'All proof comparison controls passed.'
)
# Preserve the repository as the working directory for Lake's relative paths.
lake env "$work/compare" project < "$archive/proof.jsonl"
