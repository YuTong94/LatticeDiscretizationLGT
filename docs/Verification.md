# Reproducing the verification

## Lean

From a fresh checkout, with Git, Bash and [Elan](https://github.com/leanprover/elan) available, run the following from the repository root.

```sh
lake exe cache get
bash verify.sh
git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json
```

The first command fetches cached Mathlib artifacts. The project uses [Lean 4.19.0](../lean-toolchain) and [Mathlib 4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). [The manifest](../lake-manifest.json) records exact Git revisions for all nine Lake packages. A fresh checkout needs network access for these downloads. The upstream Yang–Mills repositories are independent of this build.

[`verify.sh`](../verify.sh) performs four checks.

1. It compares every file under [`KSRefinement/`](../KSRefinement) with the imports in [the library root](../KSRefinement.lean). It rejects missing or duplicate imports and the tokens `sorry`, `admit`, `axiom` and `native_decide` in the sources, including comments.
2. It invokes `lake build`. [The Lake configuration](../lakefile.toml) treats warnings in the project as errors.
3. It runs `lake env lean -DwarningAsError=true Audit.lean`. [The audit](../Audit.lean) type-checks (P) against an explicit physical statement. This check fails if a proof starts requiring an extra hypothesis. It independently spells out both traces, the separate half trace for each loop, the ordered insertion and the effect of rescaling the thermal and spatial clocks. It checks all named milestones and scans all safe project declarations including private and generated helpers. The transitive traversal follows imported dependencies and permits only `propext`, `Classical.choice` and `Quot.sound`. The audit checks that `KS.Paper.theorem_P` uses `KS.SpatialFlow.Local.heat_to_loops`. A separate traversal checks that the main theorems do not use the optional absolute conditional response argument of §11.
4. [KernelReplay.lean](../KernelReplay.lean) starts the Lean kernel with only external dependencies, then replays the compiled project declarations in module dependency order. The kernel checks the proof terms again. Each repeated equation lemma must agree in type and universe parameters with the earlier one. Its proof is checked under a fresh name. Compiler-generated partial recursion helpers and unsafe runtime specializations are outside this replay. The script uses Lean 4.19's own kernel, so this is a separate run of the same checker. It does not reprove Mathlib.

The default run prints the types of 1,780 named milestones and individual axiom reports for 46 key results. Use `KS_PRINT_ALL_AXIOMS=1 bash verify.sh` for an additional report for each named declaration. This takes longer because Lean traverses many of the same dependencies repeatedly. Both modes check the entire library.

### Reading the result

For this snapshot the audit reported **25,002 safe declarations** across **1,670 project modules**, including **17,903 theorem entries**. The only axioms encountered were `propext`, `Quot.sound` and `Classical.choice`. The count covers generated declarations as well as handwritten proofs. The import-only root, the audit program and the dependency libraries are outside the project count.

The replay checked **24,967 declarations**, including all **17,903 theorem entries**. It rechecked 53 repeated proofs and excluded 35 partial recursion helpers and 5,511 unsafe runtime entries. The 35 helpers are included in the axiom scan. The separate dependency check found that 38 main proofs are independent of the six modules for the optional response argument.

Negative tests used temporary files outside the project.

* The script rejected missing and duplicate imports and each of the four prohibited tokens.
* The audit rejected a private helper that used an imported theorem depending on an extra axiom. It also rejected adding a hypothesis to the proof of (P) and adding a response theorem to the list of main proofs.
* In a one-theorem test project, replay accepted a proof of `True`. When given the same proof term with its declared type changed to `False`, the kernel rejected it for a type mismatch.

To inspect the main statements after building, run

```sh
lake env lean --stdin <<'LEAN'
import KSRefinement
#check KS.Paper.theorem_P
#check KS.Paper.scaled_thermal
#check KS.Paper.regular_comparison
#print axioms KS.Paper.theorem_P
#check KS.PhysicalParameters.theorem_P
#check KS.PhysicalParameters.correlation_refinement
#check KS.PhysicalParameters.product_refinement
#check KS.PhysicalParameters.connected_refinement
#check KS.PhysicalParameters.cumulant_refinement
#print KS.PhysicalParameters
#print KS.RefinementBound
#print axioms KS.PhysicalParameters.theorem_P
LEAN
```

The [physical statement](FiniteLattice.md#the-limit-in-13) uses the parameters and rectangle list specified in the manuscript. Theorems with names such as `PhysicalParameters.trace_refinement` and `response_trace_refinement` are earlier conditional reductions. They remain available with their original hypotheses. The audit verifies Lean declarations and their dependencies. The [status guide](Status.md) describes how their definitions correspond to the manuscript.

### Local verification conditions

This snapshot was checked with the Linux x86-64 release of Lean 4.19.0 (`6caaee842e94`). The clean build of the project used locally cached dependencies. For all nine packages, 7,301 Lean, configuration and license files matched archives of the exact revisions in the manifest. The offline run used a temporary `.lake/package-overrides.json` to locate those packages. This file and all compiled artifacts are excluded from the repository. The checked-in manifest uses the upstream Git URLs.

## Cross-checks with other kernels

[The final cross-checks](KernelChecks.md#final-proof-and-revised-paper) used the proof sources at `fa2931a`. Lean 4.36.0 and Nanoda 0.4.17 each accepted all 89,443 entries in one export, including all 67,287 theorem entries with dependencies. The [kernel report](KernelChecks.md) records the file digests, the [known kernel issues considered](KernelChecks.md#why-check-beyond-the-pinned-build), the controls and the reproduction commands. Lean’s bundled `leanchecker-paranoid` also accepted the full export. The [term comparison](KernelChecks.md#comparing-terms-with-the-compiled-project) matched all declarations against the pinned 4.19.0 build and detected changes in both the statement and proof controls, even when the altered versions were type-correct.

## Manuscript

The [70-page revision](../paper/KS_spatial_refinement.pdf) has a separate source tree. Run `bash paper/build.sh` to rebuild it. Two independent builds gave the same bytes with this TeX installation. The [instructions for the correspondence](../paper/README.md#check-the-index) use the pinned Lean environment. All 260 labels are indexed. The 1,733 distinct citations comprise 1,641 theorems, 26 fields of structures and 66 definitions or other declarations. The kernel counts the 26 projections of propositions as theorem entries. Each main-proof label requires at least one theorem apart from projections. The source link is obtained from Lean’s recorded identifier span. The checker reads the span in the module and verifies that it spells the declared name or a complete suffix of that name. The heading checks cover the section, subsection and paragraph titles. The script also checks the archived hashes, the verbatim statement of (P) and the reviewed block of physical definitions.

`bash paper/verify.sh` traverses the proof dependencies of (P) and the union of the citations. The former includes 1,530 citations, with 1,452 theorems and 22 projected fields. The other 203 citations include 189 theorems and four projected fields. All cited dependencies passed the axiom and Section 11 checks. A temporary citation of `KS.Response.q1` was rejected. The additional `--export` option compares all cited names, modules and declaration kinds with a kernel export manifest. At `fa2931a` the check located all 1,733 citations. The [statement audit](StatementAudit.md) explains the different roles of the two sets. At `55d719d` this test matched all 1,666 citations then present and reported 28 missing citations when given the older export from `5dedd91`.

In a temporary copy the [index controls](../paper/test_check.py) rejected a missing row, a main-proof row classified as background, an unknown name, a definition in place of a proof, a repeated citation, stale output, an unlabeled subsection or paragraph, a proposition labeled only through a nested equation, an unlabeled lemma, an unlabeled equation, an edited statement of (P) and a changed exponent. Additional tests rejected a field as the only theorem, a field paired with a theorem assuming the same structure, an impossible line or column and an incorrect identifier. They also tested rejection of an unaudited citation and missing or inconsistent entries in a sample export manifest. The unchanged copy passed before and after these tests. The checker validates the index. The [model audit](ModelAudit.md) and [statement guide](StatementAudit.md) explain the mathematical identification of the objects and the scope of the results.

[The PDF text check](../paper/check_pdf.py) uses Poppler’s `pdftotext`. Before adding the [Unicode mappings](../paper/copy-math.tex), this check found control characters and private-use code points, and sums, products and integrals could be extracted as ordinary letters. The corrected revision passed the check. The complete 150 dpi RGB renders before and after the mapping change had identical bytes on this installation. Extraction of two-dimensional mathematics still depends on the reader.

### Archived draft

Install pdfLaTeX and `latexmk`. On Ubuntu the workflow installs `latexmk`, `texlive-latex-extra` and `texlive-fonts-recommended`. Then run

```sh
bash manuscript/build.sh
```

[The build script](../manuscript/build.sh) fixes the document timestamp, uses multiple passes as needed and checks the final log for unresolved or duplicate references. The included [57-page PDF](../manuscript/KS_spatial_refinement_revised.pdf) was regenerated from the [TeX source](../manuscript/KS_spatial_refinement_revised.tex). Two clean runs on the same local TeX installation produced identical bytes. Different TeX distributions can produce different PDFs.

## Continuous integration

[The workflow](../.github/workflows/verify.yml) runs separate Lean and LaTeX jobs on pushes, pull requests and manual dispatch. Each job uses read-only repository permissions. Action versions are pinned to commits. The Lean job checks the manuscript index against compiled declarations and verifies that the dependency pins are unchanged. The manuscript job also checks the extracted text of the new PDF with Poppler. The jobs have no release or deployment step.

The current index step and the example in the README were executed locally. The job definitions were parsed as YAML and the shell steps passed Bash syntax checks. An earlier version of the workflow was checked with [actionlint](https://github.com/rhysd/actionlint/releases/tag/v1.7.12), and [CITATION.cff](../CITATION.cff) was validated against the [Citation File Format 1.2.0 schema](https://citation-file-format.github.io/1.2.0/schema.json). For a separate check of the adapted arguments' provenance, see [external source verification](ExternalSources.md#provenance-and-reproduction).
