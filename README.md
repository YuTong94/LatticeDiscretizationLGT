# Spatial Discretization Error Bounds for Equal-Time Thermal Correlations in Kogut–Susskind Lattice Gauge Theory

[Paper](paper/KS_spatial_refinement.pdf) · [Paper sources](paper/README.md) · [Main theorem](KSRefinement/PaperStatement.lean#L33) · [Proof guide](docs/Status.md) · [Verification](docs/Verification.md) · [How to cite](#how-to-cite)

**Lean proves the dyadic comparison (P) from the physical parameters.** The result concerns the $2+1$ dimensional $SU(2)$ Kogut–Susskind Hamiltonian on a periodic square. It covers finite products of rectangular Wilson loops evaluated on the same initial configuration. The rectangles may overlap, repeat or have different positive flow times.

[Model audit](docs/ModelAudit.md) · [Guide to the eight statements](docs/StatementAudit.md) · [Full statement index](docs/Correspondence.md) · [Mathematical changes](docs/MathematicalChanges.md) · [Independent kernel checks](docs/KernelChecks.md)

## Statement

Fix $G,L,\beta,a_0>0$ with $N=L/a_0$ a positive integer. Fix the rectangles on the initial grid and their physical flow times. At spacing $a_n=a_0/2^n$, let $R_n$ be the normalized thermal trace on the gauge-invariant Hilbert space.

[`KS.Paper.theorem_P`](KSRefinement/PaperStatement.lean#L33) gives a real limit $v$, constants $C,c>0$ and a threshold $n_0$ such that for all $m\ge n\ge n_0$,

```math
\max\left\lbrace |R_n-R_m|, |R_n-v| \right\rbrace
\le C\exp\left(-c [\log(L/a_n)]^{10^{-11}}\right).
```

The [two trace sums](KSRefinement/PaperTrace.lean#L26) converge in every orthonormal basis, and the denominator is strictly positive. The constants are independent of both cutoff levels and all four bases used to compute the two quotients. The comparison gives no numerical cutoff for a prescribed accuracy.

[The change of units](KSRefinement/PaperUnits.lean#L156) identifies the normalized traces before and after setting the side to one. [The joint estimate in §§4 and 6](KSRefinement/PaperHistory.lean#L97) proves the conditional comparison and the first-failure bound with a single choice of thresholds for all finer meshes.

### Further verified results

[An additional Lean result](KSRefinement/PhysicalSharperRate.lean) proves the same bounds with the larger exponent $5\cdot 10^{-10}$. The [scale calculation](docs/Comparison.md#a-sharper-logarithmic-exponent) uses the two error estimates from §10. The limit is unchanged.

| Lean theorem in `KS.PhysicalParameters` | What it proves |
| --- | --- |
| [`spatial_refinement`](KSRefinement/PhysicalSpatialRefinement.lean) | Cauchy convergence, both rates and summability of the absolute errors and consecutive differences for the real part of the normalized trace. |
| [`correlation_refinement`](KSRefinement/PhysicalCorrelations.lean) | The same result for the real spectral correlation with no basis argument. |
| [`product_refinement`](KSRefinement/PhysicalTraceBounds.lean) | The numerator is written using the Gibbs operator and a product of individual multiplication operators. |
| [`connected_refinement`](KSRefinement/PhysicalConnected.lean) | The two-loop connected correlation in §1.3 of the archived draft, including the error estimate via `covariance_error`. |
| [`cumulant_refinement`](KSRefinement/PhysicalCumulants.lean) | Connected correlations for any positive finite number of loop positions. |

The proof constructs the finite-lattice spectrum and heat kernel. All microscopic, multiscale and Wilson-flow estimates needed for these theorems have been proved. The [status guide](docs/Status.md) distinguishes this result from conditional intermediate theorems. Section 11 is outside the main proof.

The scope is dyadic spatial refinement at fixed physical volume, inverse temperature, coupling, contours and positive smoothing times. Regulator independence, unflowed loops and dynamical correlations are outside this statement.

## Verify the project

Install Git and [Elan](https://github.com/leanprover/elan). From the repository root, run

```sh
lake exe cache get
bash verify.sh
```

The [toolchain](lean-toolchain) pins Lean 4.19.0. The [manifest](lake-manifest.json) pins Mathlib and its dependencies. The [verification script](verify.sh) checks the source inventory, rejects placeholders, builds with warnings as errors, audits transitive dependencies and replays compiled declarations with the Lean kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [reproduction notes](docs/Verification.md) and [GitHub Actions](.github/workflows/verify.yml).

After the build, inspect the statement and assumptions directly.

```sh
lake env lean --stdin <<'LEAN'
import KSRefinement.PaperStatement
#check KS.Paper.theorem_P
#print axioms KS.Paper.theorem_P
#check KS.PhysicalParameters.theorem_P
#print KS.PhysicalParameters
#print KS.RefinementBound
#print axioms KS.PhysicalParameters.theorem_P
LEAN
```

## Reading guide

| Paper | Lean proof and background |
| --- | --- |
| §1 | [Physical theory, trace and observables](docs/FiniteLattice.md) |
| §2 | [Microscopic heat kernel and initial Taylor data](docs/Microscopic.md) |
| §§3–4 | [Gaussian estimates](docs/Gaussian.md), [uniform inverse and Morse bounds](docs/Uniformity.md), [loop coefficients](docs/LoopCoefficients.md) |
| §§5–6 | [Coercivity, exceptional histories and common-grid comparison](docs/Status.md#which-estimates-are-available) |
| §§7–8 | [Small gauges, reconstruction and slice estimates](docs/Slice.md) |
| §9 | [Nonlinear lattice Wilson-flow comparison](docs/WilsonFlow.md) |
| §10 | [Combining the two comparisons](docs/Comparison.md) |
| Archived §12 | [Guide to the three priority checks](docs/Review.md) |

[Progress](PROGRESS.md) records the verified milestones. [The library root](KSRefinement.lean) imports every module. [The theorem index](docs/TheoremIndex.md) lists additional entry points and their hypotheses.

## Manuscript and attribution

The [paper](paper/KS_spatial_refinement.pdf) presents the checked proof in ten sections. The [statement index](docs/Correspondence.md) links the proof to Lean, and the [change log](docs/MathematicalChanges.md) records its relationship to the original draft. With pdfLaTeX and `latexmk` installed, run `bash paper/build.sh` to compile the paper. The [paper guide](paper/README.md) gives the commands for checking the statement index.

[External sources](docs/ExternalSources.md) and [third-party notices](THIRD_PARTY.md) describe the adapted Yang–Mills proofs and their licenses. The repository specifies no project-wide license for the original material.

## How to cite

Yu Tong. [*Spatial Discretization Error Bounds for Equal-Time Thermal Correlations in Kogut–Susskind Lattice Gauge Theory*](https://github.com/YuTong94/LatticeDiscretizationLGT/blob/f9347f308a752156a09064aaab1076082c76b165/paper/KS_spatial_refinement.pdf). Manuscript, December 2026.

```bibtex
@unpublished{tong2026spatial,
  author = {Tong, Yu},
  title  = {Spatial Discretization Error Bounds for Equal-Time Thermal Correlations in {Kogut--Susskind} Lattice Gauge Theory},
  year   = {2026},
  month  = dec,
  note   = {Manuscript},
  url    = {https://github.com/YuTong94/LatticeDiscretizationLGT/blob/f9347f308a752156a09064aaab1076082c76b165/paper/KS_spatial_refinement.pdf}
}
```

If you also use the Lean formalization, please cite the software using the metadata in [CITATION.cff](CITATION.cff) and include the commit you used.
