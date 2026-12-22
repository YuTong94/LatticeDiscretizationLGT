#!/usr/bin/env python3
"""Check manuscript labels against declarations read by Lean and make the reader's index."""

import argparse
import csv
import hashlib
import re
from collections import Counter
from functools import cache
from pathlib import Path
from typing import NamedTuple

PAPER = Path(__file__).resolve().parent
REPO = PAPER.parent
DEST = REPO / "docs/Correspondence.md"
SOURCE = PAPER / "KS_spatial_refinement.tex"
STATUS = {
    "Checked": "The declarations prove the result in the stated scope or justify the indicated setup.",
    "Context": "Background or bibliographic discussion in the closing notes.",
}
MARKERS = {"both": "", "P": " (P)", "RT": " (RT)", "separate": "†"}
# Keep each main result linked to its precise statement even after regenerating the index.
REQUIRED = {
    "thm:main": "KS.Paper.theorem_P",
    "eq:CT": "KS.RealTime.timeTrace_formula",
    "thm:real-time": "KS.RealTime.theorem_real_time",
    "eq:RT": "KS.RealTime.sup_bound",
}
HEADING = re.compile(r"\\(section|subsection|subsubsection|paragraph|subparagraph)\b")
LABEL = re.compile(r"\\label\{([^}]+)\}")
RESULT = re.compile(
    r"\\begin\{(theorem|proposition|lemma|corollary|equation|align|gather|multline|definition)\}"
    r"(.*?)\\end\{\1\}", re.S
)
# SHA-256 of the original statement through (P) and of the original label
# names, one per line in source order. See docs/MathematicalChanges.md.
STATEMENT = "4ab6a1da62ab4973d9fb1555794da731deaa436f60c1ef4e7cc083d9e42269e8"
ORIGINAL_LABELS = "c665fcf627791137195c3db2b0dd85ec6e2dd4b511d370d44a4d13dd8f08a05c"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


# Covers the physical definitions, the insertion, the original (P),
# the limit bound and the exponent. Review any change against ModelAudit.
MODEL = "e381bd58f196bff3046e02ebaa659d33e97b10d523179906add59b96f631b479"
# The second statement is outside the original block. Cover the signs in
# (CT), the time box, both errors, the rate and the diagonal specialization.
REAL_TIME = "30308fca42cf97028e1a54344bc164c410a34a25d7572c610898f60ef743baa1"


def check_statement():
    model = (PAPER / "sections/01-model.tex").read_text()
    statement = re.search(r"\\label\{thm:main\}\s*\{\\upshape\s*(.*?\\\])", model, re.S)
    require(statement and hashlib.sha256(statement[1].encode()).hexdigest() == STATEMENT
            and model.count(statement[1]) == 1, "The original theorem and (P) must appear verbatim")
    begin = model.index(r"\subsection{")
    end = model.index(r"\end{theorem}", begin)
    require(hashlib.sha256(model[begin:end].encode()).hexdigest() == MODEL,
            "Review the physical definitions, quantifiers, limit and rate against the model audit")
    start = model.find(r"\paragraph{Measurements at different real times.}", end)
    stop = model.find(r"\subsection{", start)
    require(0 <= start < stop and hashlib.sha256(model[start:stop].encode()).hexdigest() == REAL_TIME,
            "Review the real-time trace, quantifiers, rate and diagonal against the model audit")


def omitted():
    result = {}
    for line in (PAPER / "omissions.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        label, reason = line.split("\t")
        require(label not in result and reason.strip(), f"Invalid archive entry {label}")
        result[label] = reason
    return result


def locations():
    labels = {}
    original = (PAPER / "original-labels.txt").read_text()
    require(hashlib.sha256(original.encode()).hexdigest() == ORIGINAL_LABELS,
            "Original label list changed")
    check_statement()
    used = re.findall(r"\\input\{(sections/[^}]+)\}", SOURCE.read_text())
    paths = [PAPER / (key + ".tex") for key in used]
    require(paths == sorted((PAPER / "sections").glob("*.tex")), "Check section files and input order")
    for path in paths:
        source = path.read_text()
        active = "\n".join(line.split("%", 1)[0] for line in source.splitlines())
        for block in RESULT.finditer(active):
            line_no = active.count("\n", 0, block.start()) + 1
            body = block[2]
            if block[1] in ("theorem", "proposition", "lemma", "corollary", "definition"):
                # A label on an enclosed formula does not identify the result.
                body = re.sub(r"^\s*(?:\[[^\]]*\]\s*)?", "", body)
                labelled = LABEL.match(body)
            else:
                labelled = LABEL.search(body)
            require(labelled, f"Unlabelled {block[1]} at {path.name} line {line_no}")
        for n, line in enumerate(active.splitlines(), 1):
            heading = HEADING.search(line)
            if heading:
                require(re.fullmatch(r"\s*\\\w+\*?\{.+\}\\label\{[^}]+\}\s*", line)
                        and len(HEADING.findall(line)) == 1 and len(LABEL.findall(line)) == 1,
                        f"Unlabelled {heading[1]} or misplaced label at {path.name} line {n}")
            for key in LABEL.findall(line):
                require(key not in labels, f"Duplicate TeX label {key}")
                labels[key] = (path, n)
    before = set(original.splitlines())
    missing = before.difference(labels)
    exc = set(omitted())
    require(missing == exc, f"Review changed archival coverage {sorted(missing ^ exc)}")
    return labels


class Declaration(NamedTuple):
    kind: str
    path: str
    role: str
    structure: str
    line: int
    start: int
    end: int
    results: tuple


def library(manifest):
    result = {}
    for row in csv.reader(manifest.open(), delimiter="\t", quoting=csv.QUOTE_NONE):
        require(len(row) == 9, "Rerun paper/Declarations.lean to obtain source positions")
        mod, kind, name, role, structure, line, start, end, results = row
        require(role in MARKERS or role == "-", f"Run paper/Declarations.lean again for {name}")
        require(kind in ("theorem", "other") and mod.startswith("KSRefinement."), row)
        require(name not in result, f"Ambiguous name {name}")
        result[name] = Declaration(
            kind, mod.replace(".", "/") + ".lean", role, structure,
            int(line), int(start), int(end), tuple(results.split()) if results != "-" else (),
        )
    return result


@cache
def source_lines(path):
    require((REPO / path).is_file(), f"Missing module {path}")
    return (REPO / path).read_text().splitlines()


def check_source(name, decl):
    """Lean records one-based lines and zero-based code point columns for the identifier."""
    lines = source_lines(decl.path)
    require(1 <= decl.line <= len(lines), f"Invalid source line for {name}")
    line = lines[decl.line - 1]
    require(0 <= decl.start < decl.end <= len(line), f"Invalid source columns for {name}")
    identifier = line[decl.start:decl.end]
    require(("." + name).endswith("." + identifier), f"Source identifier mismatch for {name}")


def check_export(path, decls, cited):
    """Compare project entries in a separate kernel export, including the original name."""
    missing = set(cited)
    for row in csv.reader(path.open(), delimiter="\t", quoting=csv.QUOTE_NONE):
        mod, kind, name, original = row
        if name not in cited:
            continue
        require(name in missing and name == original, f"Ambiguous export of {name}")
        require((kind, mod.replace(".", "/") + ".lean") == decls[name][:2],
                f"Inconsistent export entry for {name}")
        missing.remove(name)
    require(not missing, f"Missing from kernel export {sorted(missing)}")
    print(f"Located all {len(cited)} citations in the kernel export manifest.")


def render(manifest, export=None):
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
        need_proof = status == "Checked"
        require(need_proof or labels[key][0].name == "notes.tex",
                f"Main proof entry {key} must be checked")
        require(len(names.split()) == len(set(names.split())),
                f"Repeated declaration within {key}")
        if key in REQUIRED:
            require(REQUIRED[key] in names.split(), f"Missing {REQUIRED[key]} at {key}")
        links = []
        proof = False
        fields, results = set(), set()
        for name in ([] if names == '-' else names.split()):
            require(name in decls, f"Missing Lean declaration {name} for {key}")
            decl = decls[name]
            require(decl.role != "-", f"Rerun the Lean dependency audit for {name}")
            check_source(name, decl)
            marker = MARKERS[decl.role]
            if decl.structure != "-":
                fields.add(decl.structure)
                marker += " (field)"
            elif decl.kind == "theorem":
                proof = True
                results.update(decl.results)
            links.append(f"[`{name}`](../{decl.path}#L{decl.line}){marker}")
            cited.add(name)
        require(not need_proof or proof, f"No theorem for {key}")
        require(fields <= results, f"Missing result for {sorted(fields - results)} at {key}")
        data[key] = (status, explanation, "<br>".join(links) or "—")
    missing = set(labels).difference(data)
    require(not missing, f"Missing correspondence for {sorted(missing)}")
    roles = Counter(decls[n].role for n in cited)
    projections = sum(decls[n].structure != "-" for n in cited)
    proofs = sum(decls[n].kind == "theorem" and decls[n].structure == "-" for n in cited)
    if export is not None:
        check_export(export, decls, cited)
    out = [
        "# Manuscript and Lean correspondence", "",
        "The table links [the paper](../paper/KS_spatial_refinement.tex) to declarations in the compiled Lean environment. "
        "The scope column records what the named declarations cover. The [index tool](../paper/check.py) checks each link against the identifier span recorded by Lean. "
        "The mathematical interpretation requires reading the statements. See also the [model audit](ModelAudit.md) and the [change log](MathematicalChanges.md).",
        "",
    ]
    out.extend([f"The index covers {len(data)} labels and {len(cited):,} distinct declarations, "
                f"including {proofs:,} theorems apart from {projections} structure fields. "
                "All named headings, stated results and numbered equations in the main text cite at least one compiled theorem.", ""])
    out.extend(["[Lean](../paper/Declarations.lean) follows the types and proof terms of "
                "`KS.Paper.theorem_P` and `KS.RealTime.theorem_real_time`, counting each theorem itself. "
                f"Their dependency sets share {roles['both']:,} unmarked citations. "
                f"**(P)** marks {roles['P']:,} used only by the equal-time proof, "
                f"**(RT)** marks {roles['RT']:,} used only by the real-time proof, "
                f"and **†** marks {roles['separate']:,} checked separately, including the alternative continuation arguments. "
                "All citations are audited for axioms and independence from the archived response argument. "
                "Dependency membership alone does not establish that a formula matches the manuscript.", ""])
    out.extend(["A **field** states part of a structure. Each row citing a field also links to a theorem "
                "whose conclusion includes the corresponding structure. This syntactic check leaves the "
                "theorem’s hypotheses and the choice of arguments for the reader to inspect.", ""])
    out.extend(f"* **{k}** — {v}" for k, v in STATUS.items())
    previous = None
    for key, (source, line) in labels.items():
        if previous != source:
            title = re.search(r"\\section\*?\{([^}]+)\}", source.read_text())[1]
            prefix = f"{int(source.stem[:2])}. " if source.stem[:2].isdigit() else ""
            out += ["", f"## {prefix}{title}", "",
                    "| Source | Status | Scope | Lean |", "| --- | --- | --- | --- |"]
            previous = source
        state, desc, links = data[key]
        short = "(" + key[3:] + ")" if key.startswith("eq:") else key
        out.append(f"| [{short}](../{source.relative_to(REPO)}#L{line}) | {state} | {desc} | {links} |")
    out += ["", "## Scope of the revision", "",
            "The checker verifies the original wording of (P), the reviewed physical definitions, the real-time statement (CT)–(RT) "
            "and coverage of the [original labels](../paper/original-labels.txt) using SHA-256 digests. "
            "The following archival labels have no counterpart in the revised argument.", "",
            "| Archived labels | Reason |", "| --- | --- |"]
    groups = {}
    for label, reason in omitted().items():
        groups.setdefault(reason, []).append(label)
    for reason, keys in groups.items():
        names = ", ".join(f"`{k}`" for k in keys)
        out.append(f"| {names} | {reason} |")
    print(f"Checked {len(data)} labels and {len(cited)} distinct declarations.")
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--export", type=Path, help="Also match names, kinds and modules to an export manifest")
    args = parser.parse_args()
    doc = render(args.manifest, args.export)
    if args.write:
        DEST.write_text(doc)
    else:
        require(DEST.read_text() == doc, "Update docs/Correspondence.md with --write")


if __name__ == "__main__":
    main()
