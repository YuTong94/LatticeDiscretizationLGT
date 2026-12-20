# Spatial Discretization Error Bounds for Real-Time Thermal Correlations in Kogut–Susskind Lattice Gauge Theory

[Read the paper](KS_spatial_refinement.pdf) · [Start with the TeX source](KS_spatial_refinement.tex) · [View the statement index](../docs/Correspondence.md) · [See mathematical changes](../docs/MathematicalChanges.md)

The [two theorems in §1.3](sections/01-model.tex) concern the same physical Hamiltonian and the same rectangular loops at positive spatial flow times.

* **Theorem 1.1 (P)** gives a real limit and a single-logarithm bound at equal times. Its [proof ends in §10](sections/10-comparison.tex). The original statement and its reviewed model definitions are unchanged.
* **Theorem 1.2 (RT)** gives a continuous complex limit for each prescribed operator order, uniformly on every bounded box of real times. [Section 11](sections/11-euclidean.tex) proves the Euclidean comparison and short-time modulus. [Section 12](sections/12-real-time.tex) gives the two-point argument and the general comparison, with one additional logarithm for each pair of insertions. The [real-time guide](../docs/RealTime.md) maps the argument to Lean and to the earlier conditional note.

The [model audit](../docs/ModelAudit.md) checks the physical interpretations of [the equal-time trace](../KSRefinement/PaperStatement.lean) and [its real-time extension](../KSRefinement/RealTime.lean). The [statement guide](../docs/StatementAudit.md) compares the named results with their Lean formulations. The [verification report](../docs/Verification.md) describes the checks. The optional response argument in §11 of the **archived** draft is still omitted.

## Compile

Run the following from the repository root with pdfLaTeX, latexmk, Latin Modern and the usual TeX Live packages including `texlive-latex-extra` installed.

```sh
bash paper/build.sh
```

The build uses a fresh temporary directory, a fixed timestamp and a path-independent PDF trailer. It checks for unresolved references and duplicate labels or PDF destinations. The cover links directly to both theorems and the Lean verification notes. Two clean builds should agree byte for byte on the same TeX installation. Only the finished PDF is copied here.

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

[The source table](statements.tsv) lists the label, status, mathematical scope and declaration names. To regenerate the Markdown after editing the table, add `--write` to the Python command. Every entry from the main proof requires a compiled theorem. The headings in the closing notes may supply bibliographic context. The checker requires labels for all headings, numbered equations and theorem environments. It verifies the exact wording of (P), the reviewed physical definitions and the separate real-time statement (CT)–(RT) using SHA-256 digests. Each entry in the [original label list](original-labels.txt) must appear in the paper or have an explanation in the [list of omissions](omissions.tsv).

The index links each citation to the line where Lean located its identifier. It checks the spelling against the source, using the recorded columns. If an edit moves a declaration, rebuild the project and regenerate the Markdown.

A **field** describes one component of a structure. For example, `Flat.MorseData.energy` is available once the Morse data have been constructed. The same row links to `Flat.EnergyWell.morse_data`, which constructs them. A field by itself cannot satisfy a main-proof entry. For each structure whose fields are cited in a row, another theorem there must have the structure in its conclusion. The checker follows universal and existential quantifiers, conjunctions, `Nonempty` and the predicate in `KS.WithFailure`. It skips premises. This tests the syntactic form of the result. Verifying the arguments and the hypotheses of the application requires reading the linked proofs.

The index records the scope of each reference, including the use of more general results with specialized inputs. The [Lean audit](Declarations.lean) traverses the declarations cited in the table, checks that only the three standard axioms occur and excludes dependencies on the optional response argument. The manifest follows both `KS.Paper.theorem_P` and `KS.RealTime.theorem_real_time`. Unmarked links belong to both dependency sets. **(P)** and **(RT)** indicate membership in only the named set. **†** indicates a separate verification, for example the spectral proof for two insertions. The [controls](test_check.py) run in a temporary copy. Deciding whether the statement has the intended physical and mathematical meaning requires inspecting the definitions and quantifiers.
