# Reproducing the verification

## Lean

From a fresh checkout, with Git, Bash and [Elan](https://github.com/leanprover/elan) available, run the following from the repository root.

```sh
lake exe cache get
bash verify.sh
git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json
```

The first command fetches cached Mathlib artifacts. The project uses [Lean 4.19.0](../lean-toolchain) and [Mathlib 4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). [The manifest](../lake-manifest.json) records exact Git revisions for all nine Lake packages. A fresh checkout needs network access for these downloads. The upstream Yang–Mills repositories are independent of this build.

[`verify.sh`](../verify.sh) performs three checks.

1. It compares every file under [`KSRefinement/`](../KSRefinement) with the imports in [the library root](../KSRefinement.lean). It rejects missing or duplicate imports and the tokens `sorry`, `admit`, `axiom` and `native_decide` in the sources, including comments.
2. It invokes `lake build`. [The Lake configuration](../lakefile.toml) treats warnings in the project as errors.
3. It runs `lake env lean -DwarningAsError=true Audit.lean`. [The audit](../Audit.lean) prints selected theorem types and axiom lists, checks for the main declarations, then inspects every safe declaration in the imported project modules. It follows transitive dependencies, including imported declarations, and fails if any axiom other than `propext`, `Classical.choice` or `Quot.sound` occurs. The project count includes private and generated declarations. Compiler-generated unsafe runtime specializations are excluded.

### Reading the result

For this snapshot the audit reported **23,777 safe declarations** across **1,554 project modules**, including **16,978 theorem entries**. The only axioms encountered were `propext`, `Quot.sound` and `Classical.choice`. The count covers generated declarations as well as handwritten proofs. The import-only root, the audit program and the dependency libraries are outside the project count.

The verification script also rejected deliberately missing and duplicate imports and all four prohibited tokens in separate test files. In an isolated test of the audit, a private helper used an imported theorem that depended on an extra axiom. The audit rejected that dependency by name. These tests used temporary files outside the project.

To inspect just the main theorem statements, run this after the build.

```sh
lake env lean --stdin <<'LEAN'
import KSRefinement
#check KS.PhysicalParameters.exact_trace
#check KS.PhysicalParameters.trace_refinement
#check KS.PhysicalParameters.response_trace_refinement
#check KS.PhysicalParameters.replay_trace
#print KS.Construction
#print KS.ResponseConstruction
#print KS.RefinementBound
LEAN
```

The theorems `trace_refinement` and `response_trace_refinement` take [`Construction`](../KSRefinement/Assembly.lean#L50) and [`ResponseConstruction`](../KSRefinement/ResponseConvergence.lean#L77), respectively. The more specialized `replay_trace` takes the single-step and successful-history estimates. These are ordinary Lean parameters. The audit checks the proofs given those parameters. Their construction for the physical model is [a remaining mathematical obligation](Status.md). This audit does not compare the Lean statements with the text of the manuscript or independently recheck every declaration of Mathlib.

### Local verification conditions

This snapshot was checked with the Linux x86-64 release of Lean 4.19.0 (`6caaee842e94`). The clean build of the project used locally cached dependencies. For all nine packages, 7,301 Lean, configuration and license files matched archives of the exact revisions in the manifest. The offline run used a temporary `.lake/package-overrides.json` to locate those packages. This file and all compiled artifacts are excluded from the repository. The checked-in manifest uses the upstream Git URLs.

## Manuscript

Install pdfLaTeX and `latexmk`. On Ubuntu the workflow installs `latexmk`, `texlive-latex-extra` and `texlive-fonts-recommended`. Then run

```sh
bash manuscript/build.sh
```

[The build script](../manuscript/build.sh) fixes the document timestamp, uses multiple passes as needed and checks the final log for unresolved or duplicate references. The included [57-page PDF](../manuscript/KS_spatial_refinement_revised.pdf) was regenerated from the [TeX source](../manuscript/KS_spatial_refinement_revised.tex). Two clean runs on the same local TeX installation produced identical bytes. Different TeX distributions can produce different PDFs.

## Continuous integration

[The workflow](../.github/workflows/verify.yml) runs separate Lean and LaTeX jobs on pushes, pull requests and manual dispatch. Each job uses read-only repository permissions. Action versions are pinned to commits. The Lean job also checks that the build leaves the dependency pins unchanged. The jobs have no release or deployment step.

The workflow was checked locally with [actionlint](https://github.com/rhysd/actionlint/releases/tag/v1.7.12), and [CITATION.cff](../CITATION.cff) was validated against the [Citation File Format 1.2.0 schema](https://citation-file-format.github.io/1.2.0/schema.json). For a separate check of the adapted arguments' provenance, see [external source verification](ExternalSources.md#provenance-and-reproduction).
