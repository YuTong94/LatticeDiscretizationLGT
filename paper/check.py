#!/usr/bin/env python3
"""Check manuscript labels against declarations read by Lean and make the reader's index."""

import argparse
import csv
import hashlib
from pathlib import Path
import re

PAPER = Path(__file__).resolve().parent
REPO = PAPER.parent
DEST = REPO / "docs/Correspondence.md"
SOURCE = PAPER / "KS_spatial_refinement.tex"
STATUS = {
    "Checked": "Lean proves the indicated statement, possibly with different notation.",
    "Derived": "The text deduces the assertion from the listed checked results.",
    "Special case": "The proof used for (P) checks the stated specialization only.",
    "Alternative": "Lean proves the needed conclusion by a different argument. The listed result specifies its scope.",
    "Paper": "The manuscript supplies this argument. Any linked formal results cover only the explicitly indicated ingredients.",
    "Context": "Definition, explanatory calculation or literature context.",
    "Optional": "Part of the other approach in Section 11. The absolute response proof is outside the formal result.",
    "Open": "An additional hypothesis suggested for future work. It is not an input to (P).",
}
ARCHIVED = {
    "tex": "77c3644f278855c2ebebbefdb23b54c5fc04395594cff75047541047fd8fa601",
    "pdf": "60ba9b6b198fefa64409d7683656587a46c008acb3ac11ad339f56076f383ff0",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def locations():
    labels = {}
    original = REPO / "manuscript/KS_spatial_refinement_revised.tex"
    for ext, digest in ARCHIVED.items():
        path = original.with_suffix("." + ext)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Archive changed at {path}")
    used = re.findall(r"\\input\{(sections/[^}]+)\}", SOURCE.read_text())
    paths = [PAPER / (key + ".tex") for key in used]
    require(paths == sorted((PAPER / "sections").glob("*.tex")), "Check section files and input order")
    for path in paths:
        for n, line in enumerate(path.read_text().splitlines(), 1):
            for key in re.findall(r"\\label\{([^}]+)\}", line.split("%", 1)[0]):
                require(key not in labels, f"Duplicate TeX label {key}")
                labels[key] = (path, n)
    before = set(re.findall(r"\\label\{([^}]+)\}", original.read_text()))
    missing = before.difference(labels)
    require(not missing, f"Missing archival anchors {sorted(missing)}")
    return labels


def library(manifest):
    result = {}
    for row in csv.reader(manifest.open(), delimiter="\t"):
        mod, kind, name, _ = row
        require(kind in ("theorem", "other") and mod.startswith("KSRefinement."), row)
        require(name not in result, f"Ambiguous name {name}")
        result[name] = (kind, mod.replace(".", "/") + ".lean")
    return result


def render(manifest, partial):
    labels = locations()
    decls = library(manifest)
    data, cited = {}, set()
    for row in csv.reader((PAPER / "statements.tsv").open(), delimiter="\t", quoting=csv.QUOTE_NONE):
        if not row or row[0].startswith("#"):
            continue
        require(len(row) == 4, f"Expected four fields in {row}")
        key, status, explanation, names = row
        require(key in labels and key not in data, f"Unknown or repeated label {key}")
        require(status in STATUS and explanation and "|" not in explanation, f"Invalid row {row}")
        need_proof = status in {"Checked", "Derived", "Special case", "Alternative"}
        links = []
        proof = False
        for name in ([] if names == '-' else names.split()):
            require(name in decls, f"Missing Lean declaration {name} for {key}")
            kind, target = decls[name]
            require((REPO / target).is_file(), f"Missing module {target}")
            proof |= kind == "theorem"
            links.append(f"[`{name}`](../{target})")
            cited.add(name)
        require(not need_proof or proof, f"No theorem for {key}")
        data[key] = (status, explanation, "<br>".join(links) or "—")
    missing = set(labels).difference(data)
    require(partial or not missing, f"Missing correspondence for {sorted(missing)}")
    out = [
        "# Manuscript and Lean correspondence", "",
        "The table links [the paper](../paper/KS_spatial_refinement.tex) to declarations in the compiled Lean environment. "
        "The scope column records what the named declarations cover. Existence and declaration kind are checked by [the index tool](../paper/check.py). "
        "The mathematical interpretation requires reading the statements. See also the [model audit](ModelAudit.md) and the [change log](MathematicalChanges.md).",
        "",
    ]
    if missing:
        out.extend([f"This is an interim index with {len(data)} of {len(labels)} labels mapped.", ""])
    out.extend(f"* **{k}** — {v}" for k, v in STATUS.items())
    previous = None
    for key, (source, line) in labels.items():
        if key not in data:
            continue
        if previous != source:
            title = re.search(r"\\section\{([^}]+)\}", source.read_text())[1]
            out += ["", f"## {int(source.stem[:2])}. {title}", "",
                    "| Source | Status | Scope | Lean |", "| --- | --- | --- | --- |"]
            previous = source
        state, desc, links = data[key]
        short = "(" + key[3:] + ")" if key.startswith("eq:") else key
        out.append(f"| [{short}](../{source.relative_to(REPO)}#L{line}) | {state} | {desc} | {links} |")
    print(f"Checked {len(data)} labels and {len(cited)} distinct names. {len(missing)} labels left.")
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--partial", action="store_true", help="Allow work in progress outside CI")
    args = parser.parse_args()
    doc = render(args.manifest, args.partial)
    if args.write:
        DEST.write_text(doc)
    else:
        require(DEST.read_text() == doc, "Update docs/Correspondence.md with --write")


if __name__ == "__main__":
    main()
