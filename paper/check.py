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
    "Checked": "The declarations prove the result in the stated scope or justify the indicated setup.",
    "Context": "Background or bibliographic discussion in the closing notes.",
}
HEADING = re.compile(r"\\(section|subsection|subsubsection|paragraph|subparagraph)\b")
LABEL = re.compile(r"\\label\{([^}]+)\}")
RESULT = re.compile(
    r"\\begin\{(theorem|proposition|lemma|corollary|equation|align|gather|multline|definition)\}"
    r"(.*?)\\end\{\1\}", re.S
)
ARCHIVED = {
    "tex": "77c3644f278855c2ebebbefdb23b54c5fc04395594cff75047541047fd8fa601",
    "pdf": "60ba9b6b198fefa64409d7683656587a46c008acb3ac11ad339f56076f383ff0",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


# Covers the physical definitions, the insertion, the original (P),
# the limit bound and the exponent. Review any change against ModelAudit.
MODEL = "303ca36c375b1dc92e2e2e30fbeb9afcdefc148ee262c7271c19a8649b4cf17e"


def check_statement(archive):
    model = (PAPER / "sections/01-model.tex").read_text()
    statement = archive.split(r"\noindent\textbf{Theorem (proposed).}\quad" + "\n", 1)[1]
    statement = statement.split(r"\]", 1)[0] + r"\]"
    require(model.count(statement) == 1, "The original theorem and (P) must appear verbatim")
    begin = model.index(r"\subsection{Hamiltonian and physical trace}")
    end = model.index(r"\end{theorem}", begin)
    require(hashlib.sha256(model[begin:end].encode()).hexdigest() == MODEL,
            "Review the physical definitions, quantifiers, limit and rate against the model audit")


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
    original = REPO / "manuscript/KS_spatial_refinement_revised.tex"
    for ext, digest in ARCHIVED.items():
        path = original.with_suffix("." + ext)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Archive changed at {path}")
    check_statement(original.read_text())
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
    before = set(re.findall(r"\\label\{([^}]+)\}", original.read_text()))
    missing = before.difference(labels)
    exc = set(omitted())
    require(missing == exc, f"Review changed archival coverage {sorted(missing ^ exc)}")
    return labels


def library(manifest):
    result = {}
    for row in csv.reader(manifest.open(), delimiter="\t", quoting=csv.QUOTE_NONE):
        mod, kind, name, role = row
        require(role in ("P", "separate", "-"), f"Run paper/Declarations.lean again for {name}")
        require(kind in ("theorem", "other") and mod.startswith("KSRefinement."), row)
        require(name not in result, f"Ambiguous name {name}")
        result[name] = (kind, mod.replace(".", "/") + ".lean", role)
    return result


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
        links = []
        proof = False
        for name in ([] if names == '-' else names.split()):
            require(name in decls, f"Missing Lean declaration {name} for {key}")
            kind, target, role = decls[name]
            require(role != "-", f"Rerun the Lean dependency audit for {name}")
            require((REPO / target).is_file(), f"Missing module {target}")
            proof |= kind == "theorem"
            marker = "†" if role == "separate" else ""
            links.append(f"[`{name}`](../{target}){marker}")
            cited.add(name)
        require(not need_proof or proof, f"No theorem for {key}")
        data[key] = (status, explanation, "<br>".join(links) or "—")
    missing = set(labels).difference(data)
    require(not missing, f"Missing correspondence for {sorted(missing)}")
    used = sum(decls[n][2] == "P" for n in cited)
    if export is not None:
        check_export(export, decls, cited)
    out = [
        "# Manuscript and Lean correspondence", "",
        "The table links [the paper](../paper/KS_spatial_refinement.tex) to declarations in the compiled Lean environment. "
        "The scope column records what the named declarations cover. Existence and declaration kind are checked by [the index tool](../paper/check.py). "
        "The mathematical interpretation requires reading the statements. See also the [model audit](ModelAudit.md) and the [change log](MathematicalChanges.md).",
        "",
    ]
    out.extend([f"The index covers {len(data)} labels and {len(cited)} distinct declarations. "
                "All named headings, stated results and numbered equations in Sections 1–10 cite at least one compiled theorem.", ""])
    out.extend([f"Of these, {used:,} occur in the transitive dependencies of `KS.Paper.theorem_P`, "
                f"including the theorem itself. The other {len(cited) - used} carry a **†**. "
                "They include separate proofs of the physical identifications and paper-specific statements of estimates. "
                "[Lean checks](../paper/Declarations.lean) the axioms and independence from Section 11 for the entire cited set. "
                "Dependency membership alone does not establish that a formula matches the manuscript.", ""])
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
            "The [archived manuscript](../manuscript/KS_spatial_refinement_revised.tex) is unchanged. "
            "The checker compares the text of (P) with the original and checks the block of reviewed physical definitions. "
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
