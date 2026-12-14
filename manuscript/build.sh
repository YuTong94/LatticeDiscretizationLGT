#!/usr/bin/env bash
# Fix the PDF timestamp to the date printed in the draft.
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1 TZ=UTC
draft=KS_spatial_refinement_revised
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error "$draft.tex"
test -s "$draft.pdf"
if grep -Eq 'LaTeX Warning: (There were undefined references|.*multiply defined|Reference .* undefined|Citation .* undefined)' "$draft.log"; then
  echo "Check the cross-references in the LaTeX log" >&2
  exit 1
fi
