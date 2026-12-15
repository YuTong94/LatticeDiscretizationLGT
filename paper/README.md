# Publication manuscript

[Read the revision](KS_spatial_refinement.pdf) · [Start with the TeX source](KS_spatial_refinement.tex) · [View the statement index](../docs/Correspondence.md) · [See mathematical changes](../docs/MathematicalChanges.md)

This manuscript has its own sources, build directory and output. The [archived draft](../manuscript/KS_spatial_refinement_revised.tex) is preserved. The proof of (P) ends in §10. The revision omits the alternative response argument in §11 of the archive.

The publication edit is in progress. The revision follows the checked proof of (P). Sections 2–9 are being reviewed for precise agreement with the declarations used in that proof. [The model audit](../docs/ModelAudit.md) explains the connection between the physical formulas and [the paper theorem](../KSRefinement/PaperStatement.lean).

## Compile

Run the following from the repository root with pdfLaTeX, latexmk, Latin Modern and the usual TeX Live packages including `texlive-latex-extra` installed.

```sh
bash paper/build.sh
```

The build uses a fresh temporary directory, a fixed timestamp and a path-independent PDF trailer. Two clean builds should agree byte for byte on the same TeX installation. Only the finished PDF is copied here. It never runs the archival build.

## Check the index

After [building the Lean library](../docs/Verification.md), run the following commands in the repository root.

```sh
manifest=$(mktemp)
lake env lean -DwarningAsError=true --run paper/Declarations.lean "$manifest"
python3 paper/check.py "$manifest" --partial
rm -- "$manifest"
```

[The source table](statements.tsv) gives the label, scope category, mathematical interpretation and exact declaration names. To regenerate the Markdown after an edit, add `--write` to the Python command. The interim `--partial` flag permits the remaining labels in the middle sections. Omitting it requires every label to have an entry. The script also checks both archive hashes, the verbatim statement of (P), the reviewed physical definitions and the names and declaration kinds in the compiled environment. Every archived label must appear either in the revision or in the [list of omissions](omissions.tsv) with a reason. The index is a reading aid. It cannot establish equivalence between prose and a formal statement.
