#!/usr/bin/env python3
"""Check the text layer of the publication PDF with Poppler."""

from pathlib import Path
import subprocess
import sys


def check(pdf):
    text = subprocess.check_output(
        ["pdftotext", "-enc", "UTF-8", "-layout", str(pdf), "-"], encoding="utf-8"
    )
    invalid = {
        f"U+{ord(c):04X}" for c in text
        if (ord(c) < 32 and c not in "\n\t\r\f")
        or "\ue000" <= c <= "\uf8ff" or c == "\ufffd"
    }
    if invalid:
        raise SystemExit(f"Invalid characters in extracted text {sorted(invalid)}")
    if "??" in text:
        raise SystemExit("Unresolved reference in extracted text")
    # These glyphs occur in the paper and can otherwise silently turn
    # into ordinary letters, for example X in place of a summation sign.
    missing = set("∑∏∫ℂ𝔼ℕℙℝℤ").difference(text)
    if missing:
        raise SystemExit(f"Missing mathematical symbols {sorted(missing)}")
    pages = text.rstrip("\f").split("\f")
    for index, page in enumerate(pages, 1):
        if not page.strip():
            raise SystemExit(f"Empty page {index}")
    print(f"Checked the text layer on {len(pages)} pages.")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("Supply at most one PDF path")
    check(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("KS_spatial_refinement.pdf"))
