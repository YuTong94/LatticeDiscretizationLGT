# Reproducing the verification

## Lean

From a fresh checkout, with Git, Bash and [Elan](https://github.com/leanprover/elan) available, run the following from the repository root.

```sh
lake exe cache get
bash verify.sh
git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json
```

The first command fetches cached Mathlib artifacts. The project uses [Lean 4.37.1](../lean-toolchain) and [Mathlib 4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). [The manifest](../lake-manifest.json) records exact Git revisions for all nine Lake packages. A fresh checkout needs network access for these downloads. The upstream Yang–Mills repositories are independent of this build.

[`verify.sh`](../verify.sh) performs five checks.

1. It compares every file under [`KSRefinement/`](../KSRefinement) with the imports in [the library root](../KSRefinement.lean). It rejects missing or duplicate imports and the tokens `sorry`, `admit`, `axiom` and `native_decide` in the sources, including comments.
2. It invokes `lake build`. [The Lake configuration](../lakefile.toml) treats warnings in the project as errors.
3. It runs `lake env lean -DwarningAsError=true Audit.lean`. [The audit](../Audit.lean) type-checks (P) against an explicit physical statement. This check fails if a proof starts requiring an extra hypothesis. It independently spells out both traces, the separate half trace for each loop, the ordered insertion and the effect of rescaling the thermal and spatial clocks. It checks all named milestones and scans all safe project declarations including private and generated helpers. The transitive traversal follows imported dependencies and permits only `propext`, `Classical.choice` and `Quot.sound`. The audit checks that `KS.Paper.theorem_P` uses `KS.SpatialFlow.Local.heat_to_loops`. A separate traversal checks that the main theorems do not use the optional absolute conditional response argument in §11 of the archived draft.
4. [KernelReplay.lean](../KernelReplay.lean) starts the Lean kernel with only external dependencies, then replays the compiled project declarations in module dependency order. The kernel checks the proof terms again. Each repeated equation lemma must agree in type and universe parameters with the earlier one. Its proof is checked under a fresh name. Compiler-generated partial recursion helpers and unsafe runtime specializations are outside this replay. The script uses Lean 4.37's own kernel, so this is a separate run of the same checker. It does not reprove Mathlib.
5. [RealTimeAudit.lean](../RealTimeAudit.lean) checks (RT), the signed Heisenberg evolution, the Euclidean trace at the endpoint, agreement on the time diagonal, the number of logarithms and the use of common coefficients. It follows the dependencies of the main proof, the direct scalar proof and the spectral two-point proof. Each must contain the required steps and be independent of the archived response argument.

The message about “Section 11” in the original audit log refers to the archived response argument. The current [Section 11](../paper/sections/11-euclidean.tex) proves the Euclidean input used by (RT).

The default run of `Audit.lean` prints the types of 1,780 named milestones and individual axiom reports for 46 key results. Use `KS_PRINT_ALL_AXIOMS=1 bash verify.sh` for an additional report for each named declaration. This takes longer because Lean traverses many of the same dependencies repeatedly. Both modes check the entire library.

### Lean 4.37.1 verification results

The full real-time library built with Lean 4.37.1 (`6be762c4573d`) on Linux x86-64. All nine package revisions matched the manifest. The audit checked **27,579 safe declarations** in **1,739 modules**, including **20,162 theorem entries**. The only axioms were `propext`, `Quot.sound` and `Classical.choice`. The 38 original selections and all three real-time proofs passed the dependency checks.

The fresh kernel replay checked **27,527 declarations**, including all **20,162 theorem entries** and 88 repeated proofs. It excluded 52 generated partial recursion helpers and three unsafe runtime entries. The axiom audit covers the 52 partial helpers. The [independent checks](KernelChecks.md#lean-4371-export) cover this same project plus its logical dependencies.

### Earlier equal-time migration

The migrated library built with Lean 4.37.1 (`6be762c4573d`) on Linux x86-64. All nine local package revisions matched the manifest. The audit checked **26,422 safe declarations** in **1,670 modules**, including **19,380 theorem entries**. It verified the explicit physical statement and the independence of all 38 selected proofs from the archived Section 11. The only axioms were `propext`, `Quot.sound` and `Classical.choice`.

The fresh kernel replay checked **26,387 declarations**, including all **19,380 theorem entries** and 87 repeated proofs. It excluded 35 generated partial recursion helpers and two unsafe runtime entries. The axiom audit covered the 35 partial helpers.

The project retains its existing import conventions with `allowNonModules` and sets a default budget of 800,000 heartbeats per declaration. [ProofDependencies.lean](../ProofDependencies.lean) traverses types and proof bodies for the audit and manuscript checks.

One helper has a stronger input type. [`KS.Shell.Moments.normal`](../KSRefinement/GaussianMoments.lean) now takes `HasLaw f (gaussianReal 0 t) μ`, which includes almost-everywhere measurability. In [Mathlib's definition of `Measure.map`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/MeasureTheory/Measure/Map.lean), the fallback for a nonmeasurable map on a nonzero measure is a point mass. Equality of pushforwards alone therefore cannot establish measurability in the degenerate Gaussian case. Both uses supply the measurability proof. The physical theorem retains its original assumptions.

### Lean 4.19.0 verification results

Before the migration, the audit reported **25,002 safe declarations** across **1,670 project modules**, including **17,903 theorem entries**. The only axioms encountered were `propext`, `Quot.sound` and `Classical.choice`. The count covers generated declarations as well as handwritten proofs. The import-only root, the audit program and the dependency libraries are outside the project count.

The replay checked **24,967 declarations**, including all **17,903 theorem entries**. It rechecked 53 repeated proofs and excluded 35 partial recursion helpers and 5,511 unsafe runtime entries. The 35 helpers are included in the axiom scan. The separate dependency check found that 38 main proofs are independent of the six modules for the optional response argument.

Negative tests used temporary files outside the project.

* The script rejected missing and duplicate imports and each of the four prohibited tokens.
* The audit rejected a private helper that used an imported theorem depending on an extra axiom. It also rejected adding a hypothesis to the proof of (P) and adding a response theorem to the list of main proofs.
* In a one-theorem test project, replay accepted a proof of `True`. When given the same proof term with its declared type changed to `False`, the kernel rejected it for a type mismatch.

### Inspecting the current statements

After building, run

```sh
lake env lean --stdin <<'LEAN'
import KSRefinement
#check KS.RealTime.theorem_real_time
#check KS.RealTime.timeTrace_formula
#check KS.RealTime.limit_diagonal
#check KS.RealTime.direct_refinement
#check KS.RealTime.twoPoint_bound
#print axioms KS.RealTime.theorem_real_time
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

The [physical statements](FiniteLattice.md#the-limit-in-13) use the parameters and ordered rectangles specified in §1. [The real-time guide](RealTime.md) gives examples for independent basis sequences and for deriving the single supremum of the maximum in (RT). Theorems with names such as `PhysicalParameters.trace_refinement` and `response_trace_refinement` are earlier conditional reductions. They remain available with their original hypotheses. The audit verifies Lean declarations and their dependencies. The [status guide](Status.md) describes how their definitions correspond to the manuscript.

### Historical verification conditions

The pre-migration snapshot was checked with the Linux x86-64 release of Lean 4.19.0 (`6caaee842e94`). The clean build of the project used locally cached dependencies. For all nine packages, 7,301 Lean, configuration and license files matched archives of the exact revisions in the manifest. The offline run used a temporary `.lake/package-overrides.json` to locate those packages. This file and all compiled artifacts are excluded from the repository. The checked-in manifest uses the upstream Git URLs.

## Cross-checks with other kernels

The [real-time export](KernelChecks.md#lean-4371-export) includes the proof dependencies from Lean and Mathlib. The term comparison matched all 102,761 declarations against the current build. Lean 4.37.1 replayed the export from an empty environment and checked all 41 named roots. Nanoda 0.4.31 and Lean’s bundled `leanchecker-paranoid` also accepted the archive.

[The historical cross-checks](KernelChecks.md#final-proof-and-revised-paper) used the proof sources at `fa2931a`. Lean 4.36.0 and Nanoda 0.4.17 each accepted all 89,443 entries in one export, including all 67,287 theorem entries with dependencies. The [kernel report](KernelChecks.md) records the file digests, the [known kernel issues considered](KernelChecks.md#why-check-beyond-the-pinned-build), the controls and the reproduction commands. Lean’s bundled `leanchecker-paranoid` also accepted the full export. The [term comparison](KernelChecks.md#comparing-terms-with-the-compiled-project) matched all declarations against the pinned 4.19.0 build and detected changes in both the statement and proof controls, even when the altered versions were type-correct.

## Manuscript

The [paper](../paper/KS_spatial_refinement.pdf) and its [sources](../paper/README.md) are in `paper/`. Run `bash paper/build.sh` to rebuild it. Two independent builds gave the same bytes with this TeX installation. The build rejects repeated PDF destinations. All 309 labels and all 14 top-level contents links were checked against the PDF page destinations. A control build that restored duplicate equation destinations was rejected.

The [instructions for the correspondence](../paper/README.md#check-the-index) use the pinned Lean environment. All 309 labels are indexed. The 1,936 distinct citations comprise 1,834 theorems, 26 fields of structures and 76 definitions or other declarations. The kernel counts the 26 projections of propositions as theorem entries. Each main-proof label requires at least one theorem apart from projections. The source link is obtained from Lean’s recorded identifier span. The checker reads the span in the module and verifies that it spells the declared name or a complete suffix of that name. The heading checks cover the section, subsection and paragraph titles. The script checks the verbatim statement of (P), the reviewed block of physical definitions, the real-time trace and theorem, and the [original label list](../paper/original-labels.txt) against SHA-256 digests.

`bash paper/verify.sh` traverses the dependencies of both theorems and of all citations. The proof of (P) uses 1,530 citations and that of (RT) uses 1,663. They share 1,513. The other 256 citations are checked separately. All cited dependencies passed the axiom checks and the check for independence of the archived response argument. A temporary citation of `KS.Response.q1` was rejected.

The additional `--export` option compares cited names, modules and declaration kinds with a kernel export manifest. It matched all 1,936 declarations in the real-time archive. In an isolated copy the original manuscript scripts from `22ccb65` also accepted the revised sources and matched the same 1,936 entries after generating the index in their original format. The [statement audit](StatementAudit.md) explains the current dependency markings. At `fa2931a` this test located all 1,733 citations then present. At `55d719d` it matched all 1,666 then present and reported 28 missing citations when given the older export from `5dedd91`.

In a temporary copy the [index controls](../paper/test_check.py) rejected a missing row, a main-proof row classified as background, an unknown name, a definition in place of a proof, a repeated citation, stale output, an unlabeled subsection or paragraph, a proposition labeled only through a nested equation, an unlabeled lemma, an unlabeled equation, an edited statement of (P) and a changed exponent. The real-time controls rejected changes to the sign of the evolution, the time box, the logarithm count and the limit argument. They also rejected a missing displacement row and a substitution for the public theorem. Additional tests rejected a field as the only theorem, a field paired with a theorem assuming the same structure, an impossible line or column and an incorrect identifier. They also tested rejection of an unaudited citation and missing or inconsistent entries in a sample export manifest. The unchanged copy passed before and after these tests. The checker validates the index. The [model audit](ModelAudit.md) and [statement guide](StatementAudit.md) explain the mathematical identification of the objects and the scope of the results.

[The PDF text check](../paper/check_pdf.py) uses Poppler’s `pdftotext`. Before adding the [Unicode mappings](../paper/copy-math.tex), this check found control characters and private-use code points, and sums, products and integrals could be extracted as ordinary letters. The corrected revision passed the check. The complete 150 dpi RGB renders before and after the mapping change had identical bytes on this installation. Extraction of two-dimensional mathematics still depends on the reader.

## Continuous integration

[The workflow](../.github/workflows/verify.yml) runs separate Lean and LaTeX jobs on pushes, pull requests and manual dispatch. Each job uses read-only repository permissions. Action versions are pinned to commits. The Lean job checks the manuscript index against compiled declarations and verifies that the dependency pins are unchanged. The manuscript job also checks the extracted text of the new PDF with Poppler. The jobs have no release or deployment step.

The current index step and the Lean examples in the README and real-time guide were executed locally. The job definitions were parsed as YAML and the shell steps passed Bash syntax checks. An earlier version of the workflow was checked with [actionlint](https://github.com/rhysd/actionlint/releases/tag/v1.7.12), and [CITATION.cff](../CITATION.cff) was validated against the [Citation File Format 1.2.0 schema](https://citation-file-format.github.io/1.2.0/schema.json). For a separate check of the adapted arguments' provenance, see [external source verification](ExternalSources.md#provenance-and-reproduction).
