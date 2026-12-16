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
old=$(lean --print-prefix)
if [[ $("$old/bin/lean" --githash) != 6caaee842e9495688c1567e78c0e68dbb96942aa ]]; then
  echo 'The original terms must be read with the pinned Lean 4.19.0' >&2
  exit 1
fi
export PATH="$old/bin:$PATH"
(cd "$archive" && sha256sum --check archive.sha256)
sha256sum --quiet --check "$archive/sources.sha256"
cmp "$archive/Strict36.lean" "$tools/Strict36.lean"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$new/src/lean/LeanExport/Parse.lean" "$here/Compare.lean" "$tools/Strict36.lean" "$work/"
(
  cd "$work"
  echo '93eb2df13abd809e8ec040acc544d0030a01024cd47e7d2c27455f8debb97972  Parse.lean' | sha256sum --check
  patch --batch --fuzz=0 --output=Parse19.lean Parse.lean "$here/reader.patch"
  echo '5fe079193ea0350a69670251e9260b5fed59f337274a008632c216997ad3d137  Parse19.lean' | sha256sum --check
  lean -DwarningAsError=true -o Parse19.olean -c Parse19.c Parse19.lean
  LEAN_PATH=. lean -DwarningAsError=true -c Compare.c Compare.lean
  leanc -O2 -o compare Parse19.c Compare.c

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
    PATH="$new/bin:$PATH" lean -DwarningAsError=true --run Strict36.lean - Nat.add_comm < "$field.jsonl"
  done
  reject_change type.jsonl type
  reject_change value.jsonl body
  echo 'All proof comparison controls passed.'
)
# Preserve the repository as the working directory for Lake's relative paths.
lake env "$work/compare" project < "$archive/proof.jsonl"
