#!/usr/bin/env bash
# Run after bash verify.sh in this checkout. The destination must be new.
set -euo pipefail
source "$(dirname "$0")/common.sh"
if [[ $# != 1 ]]; then
  echo "Usage: $0 NEW-DIRECTORY" >&2
  exit 2
fi
mkdir -- "$1"
work=$(cd "$1" && pwd)
cd "$repo"
old=$(lean --print-prefix)
if [[ $("$old/bin/lean" --githash) != 6caaee842e9495688c1567e78c0e68dbb96942aa ]]; then
  echo 'The export requires the pinned Lean 4.19.0 release' >&2
  exit 1
fi
export PATH="$old/bin:$PATH"
# Validate freshness of the local build without changing its compiler or pins.
lake build
sha256sum lean-toolchain lakefile.toml lake-manifest.json KSRefinement.lean KSRefinement/*.lean \
  Audit.lean KernelReplay.lean verify.sh tools/cross-check/* > "$work/sources.sha256"
cp "$tools"/{ExportProject.lean,Strict36.lean,roots.txt,nanoda.json} "$work/"
cd "$work"
cp "$new/src/lean/LeanExport/Basic.lean" .
echo "2e839d4ac1ef1992cfe09c489a97928ad8f8eaea3925bc76b511c6bf85e1b8aa  Basic.lean" | sha256sum --check
patch --batch --fuzz=0 --output=Export19.lean Basic.lean "$tools/adapter.patch"
echo "195af91afedda7467db4030de42e975dcd578a9eec4c17dd3c7eb9240d8778ea  Export19.lean" | sha256sum --check
lean -DwarningAsError=true -o Export19.olean -c Export19.c Export19.lean
LEAN_PATH=. lean -DwarningAsError=true -c ExportProject.c ExportProject.lean
leanc -O2 -o export-project Export19.c ExportProject.c
./export-project roots Init Nat.add_comm > valid.jsonl
python3 "$tools/negative.py" valid.jsonl invalid.jsonl
# Keep relative Lake search paths relative to the original project.
(
  cd "$repo"
  lake env "$work/export-project" all "$work/manifest.tsv" > "$work/proof.jsonl" 2> "$work/export.log" \
    || { head -20 "$work/export.log" >&2; exit 1; }
  sha256sum --quiet --check "$work/sources.sha256"
)
cat export.log
test -s proof.jsonl
test -s manifest.tsv
wc -lc proof.jsonl manifest.tsv
sha256sum proof.jsonl manifest.tsv roots.txt sources.sha256 valid.jsonl invalid.jsonl nanoda.json Strict36.lean \
  | tee archive.sha256
printf 'Saved the export in %s\n' "$work"
