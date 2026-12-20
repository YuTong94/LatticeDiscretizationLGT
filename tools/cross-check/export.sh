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
# Validate freshness of the local build without changing its compiler or pins.
lake build
shopt -s globstar
sha256sum lean-toolchain lakefile.toml lake-manifest.json KSRefinement.lean KSRefinement/**/*.lean \
  Audit.lean RealTimeAudit.lean ProofDependencies.lean KernelReplay.lean verify.sh tools/cross-check/* > "$work/sources.sha256"
cp "$tools"/{ExportProject.lean,Strict.lean,roots.txt,nanoda.json} "$work/"
cd "$work"
lean -DwarningAsError=true -c ExportProject.c ExportProject.lean
leanc -O2 -o export-project ExportProject.c -lLeanExport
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
sha256sum proof.jsonl manifest.tsv roots.txt sources.sha256 valid.jsonl invalid.jsonl nanoda.json Strict.lean \
  | tee archive.sha256
printf 'Saved the export in %s\n' "$work"
