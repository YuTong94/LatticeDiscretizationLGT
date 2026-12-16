# Spatial Discretization Error Bounds for Equal-Time Thermal Correlations in Kogut–Susskind Lattice Gauge Theory

[Read the paper](KS_spatial_refinement.pdf) · [Start with the TeX source](KS_spatial_refinement.tex) · [View the statement index](../docs/Correspondence.md) · [See mathematical changes](../docs/MathematicalChanges.md)

This directory contains the paper and its build and verification scripts. The proof of (P) ends in §10. The [change log](../docs/MathematicalChanges.md) explains the omission of the alternative response argument in §11 of the original draft.

The ten sections follow the machine-checked proof of (P). The [model audit](../docs/ModelAudit.md) explains the connection between the physical formulas and [the paper theorem](../KSRefinement/PaperStatement.lean). The [statement guide](../docs/StatementAudit.md) compares the eight named results with their Lean formulations. The [verification report](../docs/Verification.md) describes the scope of the checks.

## Compile

Run the following from the repository root with pdfLaTeX, latexmk, Latin Modern and the usual TeX Live packages including `texlive-latex-extra` installed.

```sh
bash paper/build.sh
```

The build uses a fresh temporary directory, a fixed timestamp and a path-independent PDF trailer. Two clean builds should agree byte for byte on the same TeX installation. Only the finished PDF is copied here.

The [PDF text layer](copy-math.tex) supplies Unicode mappings for extended math glyphs. With Poppler installed, run `python3 paper/check_pdf.py` to check the extracted text. CI runs this after the build. It checks for empty pages, missing mathematical symbols, unexpected characters and unresolved references. Copying an equation still requires checking the layout of fractions, limits and scripts.

## Check the index

After [building the Lean library](../docs/Verification.md), run `bash paper/verify.sh` in the repository root. This is the manuscript check in CI. To check the index against the [separate kernel export](../docs/KernelChecks.md) as well, run `bash paper/verify.sh --export /path/to/manifest.tsv`. This extra option compares names, declaration kinds and modules.

To inspect the intermediate manifest or regenerate the Markdown, use the individual commands below.

```sh
manifest=$(mktemp)
lake env lean -DwarningAsError=true --run paper/Declarations.lean "$manifest"
python3 paper/check.py "$manifest"
rm -- "$manifest"
```

[The source table](statements.tsv) lists the label, status, mathematical scope and declaration names. To regenerate the Markdown after editing the table, add `--write` to the Python command. Every entry from the main proof requires a compiled theorem. The headings in the closing notes may supply bibliographic context. The checker requires labels for all headings, numbered equations and theorem environments. It verifies the exact wording of (P) and the reviewed physical definitions using SHA-256 digests. Each entry in the [original label list](original-labels.txt) must appear in the paper or have an explanation in the [list of omissions](omissions.tsv).

The index links each citation to the line where Lean located its identifier. It checks the spelling against the source, using the recorded columns. If an edit moves a declaration, rebuild the project and regenerate the Markdown.

A **field** describes one component of a structure. For example, `Flat.MorseData.energy` is available once the Morse data have been constructed. The same row links to `Flat.EnergyWell.morse_data`, which constructs them. A field by itself cannot satisfy a main-proof entry. For each structure whose fields are cited in a row, another theorem there must have the structure in its conclusion. The checker follows universal and existential quantifiers, conjunctions, `Nonempty` and the predicate in `KS.WithFailure`. It skips premises. This tests the syntactic form of the result. Verifying the arguments and the hypotheses of the application requires reading the linked proofs.

The index records the scope of each reference, including the use of more general results with specialized inputs. The [Lean audit](Declarations.lean) traverses the declarations cited in the table, checks that only the three standard axioms occur and excludes dependencies on the optional response argument. The manifest identifies declarations used transitively in the type or proof of `KS.Paper.theorem_P` with `P`. The index marks separate verifications with †. For example, the proof works in quaternion coordinates and the matrix formula for the Pauli rotations is proved separately. The [controls](test_check.py) run in a temporary copy. Deciding whether the statement has the intended physical and mathematical meaning requires inspecting the definitions and quantifiers.
