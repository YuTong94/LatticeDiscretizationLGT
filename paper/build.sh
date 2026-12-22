#!/usr/bin/env bash
# Build the paper in a fresh directory and copy back only the checked PDF.
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797292800 FORCE_SOURCE_DATE=1 TZ=UTC
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
name=KS_spatial_refinement
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir="$out" "$name.tex"
test -s "$out/$name.pdf"
if grep -E 'Overfull|LaTeX Warning: (There were undefined references|.*multiply defined|Reference .* undefined|Citation .* undefined)|destination with the same identifier|Missing character:' "$out/$name.log"; then
  echo "Overfull lines, unresolved references, duplicate labels or link destinations, or missing glyphs" >&2
  exit 1
fi
cp "$out/$name.pdf" "$name.pdf"
