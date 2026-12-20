#!/usr/bin/env bash
# Replay an export created by export.sh, without importing the library.
set -euo pipefail
source "$(dirname "$0")/common.sh"
if [[ $# -lt 1 || $# -gt 2 ]]; then
  echo "Usage: $0 DIRECTORY [both|lean|nanoda|official|paranoid|con-ron|con-leche]" >&2
  exit 2
fi
cd "$1"
work=$PWD
sha256sum --check archive.sha256
(cd "$repo" && sha256sum --quiet --check "$work/sources.sha256")
mapfile -t roots < roots.txt
[[ ${#roots[@]} -gt 0 ]]
grep -Fxq 'KS.PhysicalParameters.theorem_P' roots.txt
grep -Fxq 'KS.RealTime.theorem_real_time' roots.txt
lean --version

check_one() {
  local kind=$1 rc=0
  local -a cmd
  case "$kind" in
    lean)
      lean -DwarningAsError=true -c Strict.c Strict.lean
      leanc -O2 -o strict Strict.c -lLeanExport
      cmd=(./strict - Nat.add_comm) ;;
    nanoda)
      nanoda_bin --help | sed -n '1p'
      cmd=(nanoda_bin nanoda.json) ;;
    official) cmd=(leanchecker --from-export) ;;
    paranoid) cmd=(leanchecker-paranoid --from-export) ;;
    con-ron|con-leche) cmd=("$kind") ;;
    *) echo "Unknown checker $kind" >&2; exit 2 ;;
  esac
  printf 'Testing %s with a valid and an invalid proof\n' "$kind"
  case "$kind" in
    lean|nanoda)
      "${cmd[@]}" < valid.jsonl > "$kind.valid.log" 2>&1
      "${cmd[@]}" < invalid.jsonl > "$kind.invalid.log" 2>&1 || rc=$? ;;
    *)
      "${cmd[@]}" valid.jsonl > "$kind.valid.log" 2>&1
      "${cmd[@]}" invalid.jsonl > "$kind.invalid.log" 2>&1 || rc=$? ;;
  esac
  case "$kind" in
    nanoda)
      [[ $rc == 101 ]]
      grep -Fq 'self.def_eq' "$kind.invalid.log" ;;
    *)
      [[ $rc == 1 ]]
      grep -Eiq 'type mismatch' "$kind.invalid.log" ;;
  esac
  printf 'Checking the complete archive with %s\n' "$kind"
  case "$kind" in
    lean) ./strict manifest.tsv "${roots[@]}" < proof.jsonl 2>&1 | tee "$kind.log" ;;
    nanoda) "${cmd[@]}" < proof.jsonl 2>&1 | tee "$kind.log" ;;
    *) "${cmd[@]}" proof.jsonl 2>&1 | tee "$kind.log" ;;
  esac
  sha256sum --check --quiet archive.sha256
}

case "${2:-both}" in
  both) check_one lean; check_one nanoda ;;
  *) check_one "$2" ;;
esac
(cd "$repo" && sha256sum --quiet --check "$work/sources.sha256")
echo "All requested checks passed."
