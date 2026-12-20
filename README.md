# Spatial Discretization Error Bounds for Real-Time Thermal Correlations in Kogut–Susskind Lattice Gauge Theory

[Paper](paper/KS_spatial_refinement.pdf) · [Sources](paper/README.md) · [Real-time theorem](KSRefinement/RealTime.lean#L38) · [Equal-time theorem](KSRefinement/PaperStatement.lean#L33) · [Verification](docs/Verification.md) · [How to cite](#how-to-cite)

**Lean proves spatial convergence of ordered thermal Wilson-loop correlations at arbitrary real times.** The result concerns the $2+1$ dimensional pure $SU(2)$ Kogut–Susskind Hamiltonian on a periodic square. The times may coincide or occur in any order. For example, the theorem covers $A_1(t)A_2(0)A_3(t)$ with the middle operator kept in place.

[Real-time proof guide](docs/RealTime.md) · [Model audit](docs/ModelAudit.md) · [Statement guide](docs/StatementAudit.md) · [Full statement index](docs/Correspondence.md) · [Mathematical changes](docs/MathematicalChanges.md) · [Independent kernel checks](docs/KernelChecks.md)

## Real-time bound (RT)

Fix $G,L,\beta,a_0>0$ with $N=L/a_0$ a positive integer. Fix an ordered family of $m$ rectangles on the initial grid. Contours may repeat or overlap. Each spatial flow time $s_j>0$ stays fixed as $a_n=a_0/2^n$ decreases. Write $H_n=H_{a_n}$ for the physical Hamiltonian and let $A_{j,n}$ multiply by the normalized trace of the flowed holonomy. The real measurement times $t_j$ enter the [physical trace](KSRefinement/RealTime.lean#L24) through Heisenberg evolution.

```math
\mathcal C_{a_n}(\mathbf t)=
\frac{\operatorname{Tr}\left(e^{-\beta H_n}
\prod_{j=1}^{m}\bigl(e^{i t_j H_n} A_{j,n} e^{-i t_j H_n}\bigr)\right)}
{\operatorname{Tr}(e^{-\beta H_n})}.
```

[Theorem 1.2](KSRefinement/RealTime.lean#L38) gives a single continuous function $\mathcal C_\infty:\mathbb R^m\to\mathbb C$ with $|\mathcal C_\infty|\le1$. For every horizon $H\ge0$ there are $C,c>0$ and $n_0$ such that, for all $n'\ge n\ge n_0$ and $q=\lfloor m/2\rfloor$,

```math
\begin{aligned}
\sup_{\mathbf t\in[-H,H]^m}
&\max\left\lbrace|\mathcal C_{a_n}(\mathbf t)-\mathcal C_{a_{n'}}(\mathbf t)|,\,
|\mathcal C_{a_n}(\mathbf t)-\mathcal C_\infty(\mathbf t)|\right\rbrace\\
&\le C\exp\left(-c\left[\log^{\circ(1+q)}(L/a_n)\right]^{10^{-11}}\right).
\end{aligned}
```

The superscript counts successive natural logarithms. Two or three loops give two logarithms. Four or five give three. The constants may depend on the physical data, family and horizon. They are uniform in the times in the box, both meshes and the four bases in the two quotients. [Both trace sums converge](KSRefinement/RealTime/Physical.lean) on the gauge-invariant Hilbert space and the partition function is strictly positive.

The proof [compares products on a common Euclidean grid](paper/sections/11-euclidean.tex), controls the change of each loop between nearby slices and [continues both ends of the product together](paper/sections/12-real-time.tex). These estimates follow from the physical data. The conclusion concerns scalar correlations on one dyadic sequence. It gives no practical cutoff, continuum Hamiltonian, regulator independence or limit at zero spatial flow time.

## Equal-time bound (P)

A common time translation [leaves the correlation unchanged](KSRefinement/RealTime/Stationarity.lean) at every mesh and in the limit. When all real times agree, the trace reduces to the product of loop multipliers on one configuration, even for different spatial flow times. [Theorem 1.1](KSRefinement/PaperStatement.lean#L33) gives a real limit and the stronger bound with **one logarithm for every product length**. Write $C_a=\mathcal C_a(0,\ldots,0)$. For some $C,c>0$ and all $n'\ge n\ge n_0$,

```math
\max\left\lbrace |C_{a_n}-C_{a_{n'}}|, |C_{a_n}-C_\infty| \right\rbrace
\le C\exp\left(-c [\log(L/a_n)]^{10^{-11}}\right).
```

This also covers a single insertion and the empty product. [The change of units](KSRefinement/PaperUnits.lean#L156) identifies the equal-time trace before and after setting the side to one. [The joint estimate in §§4 and 6](KSRefinement/PaperHistory.lean#L97) proves the conditional comparison and the first-failure bound with one choice of thresholds for all finer meshes.

### Further equal-time results

[An additional Lean result](KSRefinement/PhysicalSharperRate.lean) proves (P) and its limit bound with the larger exponent $5\cdot 10^{-10}$. The [scale calculation](docs/Comparison.md#a-sharper-logarithmic-exponent) uses the two error estimates from §10. The limit is unchanged.

| Lean theorem in `KS.PhysicalParameters` | What it proves |
| --- | --- |
| [`spatial_refinement`](KSRefinement/PhysicalSpatialRefinement.lean) | Cauchy convergence, both rates and summability of the absolute errors and consecutive differences for the real part of the normalized trace. |
| [`correlation_refinement`](KSRefinement/PhysicalCorrelations.lean) | The same result for the real spectral correlation with no basis argument. |
| [`product_refinement`](KSRefinement/PhysicalTraceBounds.lean) | The numerator is written using the Gibbs operator and a product of individual multiplication operators. |
| [`connected_refinement`](KSRefinement/PhysicalConnected.lean) | The two-loop connected correlation in §1.3 of the archived draft, including the error estimate via `covariance_error`. |
| [`cumulant_refinement`](KSRefinement/PhysicalCumulants.lean) | Connected correlations for any positive finite number of loop positions. |

## Verify the project

Install Git and [Elan](https://github.com/leanprover/elan). From the repository root, run

```sh
lake exe cache get
bash verify.sh
```

The [toolchain](lean-toolchain) pins Lean 4.37.1. The [manifest](lake-manifest.json) pins Mathlib and its dependencies. The [verification script](verify.sh) checks the source inventory, rejects placeholders, builds with warnings as errors, audits transitive dependencies and replays compiled declarations with the Lean kernel. It runs the [equal-time audit](Audit.lean) and the [real-time audit](RealTimeAudit.lean), including the independent scalar and two-point proofs. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [reproduction notes](docs/Verification.md) and [GitHub Actions](.github/workflows/verify.yml).

After the build, inspect both statements and their assumptions directly.

```sh
lake env lean --stdin <<'LEAN'
import KSRefinement.PaperStatement
import KSRefinement.RealTime
#check KS.RealTime.timeTrace_formula
#check KS.RealTime.theorem_real_time
#print axioms KS.RealTime.theorem_real_time
#check KS.RealTime.limit_diagonal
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
| §10 | [Combining the two equal-time comparisons](docs/Comparison.md) |
| §11 | [Several Euclidean insertions and short-time increments](docs/RealTime.md#time-regularity) |
| §12 | [Continuing ordered products to real time](docs/RealTime.md#the-common-sample-proof-used-by-the-main-theorem) |
| Archived §12 | [Guide to the three priority checks](docs/Review.md) |

[Progress](PROGRESS.md) records the verified milestones. [The library root](KSRefinement.lean) imports every module. [The theorem index](docs/TheoremIndex.md) lists additional entry points and their hypotheses.

## Manuscript and attribution

The [paper](paper/KS_spatial_refinement.pdf) proves (P) in §10 and (RT) in §§11–12. The [statement index](docs/Correspondence.md) links the proof to Lean, and the [change log](docs/MathematicalChanges.md) records its relationship to the original draft. With pdfLaTeX and `latexmk` installed, run `bash paper/build.sh` to compile the paper. Run `bash paper/verify.sh` to check the index against Lean and `python3 paper/check_pdf.py` to check the PDF text with Poppler. See the [paper guide](paper/README.md).

[External sources](docs/ExternalSources.md) and [third-party notices](THIRD_PARTY.md) describe the adapted Yang–Mills proofs and their licenses. The repository specifies no project-wide license for the original material.

## How to cite

Yu Tong. [*Spatial Discretization Error Bounds for Real-Time Thermal Correlations in Kogut–Susskind Lattice Gauge Theory*](paper/KS_spatial_refinement.pdf). Manuscript, December 2026.

```bibtex
@unpublished{tong2026spatial,
  author = {Tong, Yu},
  title  = {Spatial Discretization Error Bounds for Real-Time Thermal Correlations in {Kogut--Susskind} Lattice Gauge Theory},
  year   = {2026},
  month  = dec,
  note   = {Manuscript},
  url    = {https://github.com/YuTong94/LatticeDiscretizationLGT/blob/RealTimeCorrelation/paper/KS_spatial_refinement.pdf}
}
```

If you also use the Lean formalization, please cite the software using the metadata in [CITATION.cff](CITATION.cff) and include the commit you used.
