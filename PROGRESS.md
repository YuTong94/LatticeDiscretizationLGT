# Lean formalization progress

## Paused on 15 December 2026

The physical theorem (P) is proved unconditionally. The remaining task is to make every result retained in the paper correspond to a machine-checked statement, using only the strength needed in the proof. The [revised paper](paper/KS_spatial_refinement.pdf) at `a4bb0e0` preserves the archived wording of (P), its physical model, quantifiers and rate. The original sources and PDF are unchanged.

* `59a99d7` added the contour checks and a direct test of the full physical statement. Lean 4.19.0 replayed 24,858 declarations, including 17,812 theorem entries in 1,667 modules.
* `a80a03d`, `5204139` and `a4bb0e0` revised §§1, 6–7 and 2, respectively. The PDF was built twice and the changed pages were reviewed. The [correspondence](docs/Correspondence.md) maps 151 of 176 labels to 655 distinct declarations. This count includes definitions and entries whose scope still needs review.
* Resume with §3. A preliminary local draft of the slab moments and constrained inverse is separate from the checked paper. Finish the half-Hölder bound, the weighted Fourier comparison of adjacent grids and the assigned energy estimate. Then reconcile §§4–5 and 8–10, finish the correspondence and repeat the full build and independent checks. The earlier external replay covers `5dedd91` only.

## Verification status

The latest [pinned build, audit and replay](docs/Verification.md) cover the [rectangle geometry and contour identities](KSRefinement/PaperContour.lean). The audit also checks the two physical trace sums and demands both inequalities with the original exponent from the physical hypotheses alone. The 28 selected main proofs are independent of the response argument in Section 11 of the archive. The external checks below apply to an earlier snapshot.

## Result on 15 December 2026

**The dyadic spatial refinement estimate (P) is proved from the physical data.** [`KS.PhysicalParameters.theorem_P`](KSRefinement/PhysicalTraceBounds.lean) states the two inequalities of §1.3 in complex norm with exponent $10^{-11}$. Its constants precede the two cutoff levels and the two basis choices. [`correlation_refinement`](KSRefinement/PhysicalCorrelations.lean) gives the Cauchy property, both bounds and absolute summability without a basis argument.

[A sharper choice of terminal grid](docs/Comparison.md#a-sharper-logarithmic-exponent) gives the exponent $5\cdot 10^{-10}$ for the same normalized trace and limit. [The joint comparison](KSRefinement/PhysicalComparisonBounds.lean) verifies both estimates of §10 at once, uniformly in all finer levels.

[The spatial covariance estimate (T4)](docs/Slice.md#the-full-shell-covariance-estimate-t4) is also verified on the unrestricted Gaussian histories for any regular interaction and positive coupling. It includes both the gain on the spatial slice and decay with separation.

There are no additional mathematical estimates assumed in these results. Section 11 is outside the main argument. The [theorem index](docs/TheoremIndex.md) retains earlier conditional formulations, including the separate response criterion. The supplied manuscript remains unchanged.

[The quadratic reconstruction](docs/Slice.md#summing-the-quadratic-reconstruction) now has the single logarithm of §8 after heat averaging. The bound holds for all even moments and all fixed orders of spatial differences and time derivatives.

The publication revision is in progress. It retains the archived manuscript, the physical trace, the full range of finer levels and the stated exponent. Work includes a separate typeset proof, a statement-by-statement correspondence, an audit of the model and independent checking of exported proof terms. [Lean 4.36.0 and Nanoda](docs/KernelChecks.md) accepted the expanded export of 89,133 declarations at `5dedd91`, including the physical-model checks, all finite transport orders and the finite-energy minimum. The bundled `leanchecker-paranoid` accepted the same export. Two additional checkers declined the old definition of `Nat.ble`.

[The paper statement](KSRefinement/PaperStatement.lean) now quantifies directly over the physical inputs and arbitrary numerator and denominator bases. [The model audit](docs/ModelAudit.md) and [mathematical change log](docs/MathematicalChanges.md) record the Pauli, trace, Hamiltonian and Wilson flow calculations and the distinction between machine checks and interpretation.

The [separate typeset revision](paper/KS_spatial_refinement.pdf) retains the archived wording and display of (P). The [interim correspondence](docs/Correspondence.md) checks 151 labels against 655 distinct compiled declarations. Sections 2, 6 and 7 now follow the checked real-variable and finite-grid arguments. The estimates in §§3–5 and 8–9 are under review. The [build instructions](paper/README.md) distinguish the two manuscripts.

[The reflection argument](docs/Comparison.md#reflection-with-bounded-functions) now covers bounded complex observables and finite families of labels on rectangular boards with three arbitrary even tile counts.

[The physical first-failure estimate (R4)](docs/Comparison.md#uniform-first-failure-through-every-tested-level) retains the power $1/50$ in the exponential, uniformly in all microscopic levels down to the terminal mesh. It tests the actual raw plaquettes and includes the zero-step case.

The [Gaussian interpolation](docs/Gaussian.md#localization-composition-and-cutoff-comparison) now gives (G3) for every Hölder exponent strictly between zero and one on each enlarged cell. Exact composition (G4) holds on all bounded inputs, with absolute convergence on the cover.

[The uniform logarithmic kernel estimate (K1)](docs/Microscopic.md#every-finite-transport-order) now holds at any prescribed finite order. The 4.19.0 build and replay include these new results. The cross-version report records the precise earlier snapshot that was checked.

The [Haar calculation](docs/ModelAudit.md#haar-probability-and-short-time-units) proves the numerical factor $16\pi^2$ on every link. [Paper.K1](KSRefinement/PaperSlab.lean) gives the kernel estimate with the explicit prefactor and a closed endpoint bound.

The [global action gap](docs/Microscopic.md#why-the-phase-is-a-minimum) also holds for [all finite-energy curves](docs/Microscopic.md#finite-energy-paths), even against competitors that leave the chart. [Paper.K1_global](KSRefinement/PaperMinimum.lean) combines this minimum with (K1) on one endpoint window.

## How the last estimates fit together

1. **Initial data and blocking.** [The short-slab calculation](docs/Microscopic.md#identifying-the-initial-tensors) identifies the physical Taylor data. The [trajectory](KSRefinement/PhysicalTrajectory.lean) has a matched interaction, all required grouped estimates and the uniform total variation comparison on an intermediate grid.
2. **Reconstruction.** [The draw laws](KSRefinement/PhysicalDraws.lean) couple the conditional fluctuations to independent normals. [The residual bound](KSRefinement/RouteResidual.lean) and the [two-grid heat estimates](KSRefinement/StencilPair.lean) control the spatial data on a single event. The event works for every controlled reconstruction of those draws.
3. **Early Wilson times.** [The Wilson stencil](KSRefinement/WilsonStencil.lean) has a uniform coefficient bound and the required separation of colors. [The early comparison](KSRefinement/WilsonTwoGrids.lean) controls the difference between the sampled fine logarithms and the coarse logarithms up to a fixed positive time chosen from the data bound.
4. **Restart and stability.** [Exact blocking](KSRefinement/WilsonSampleSide.lean) replaces the sampled links with the corresponding fine transports. [Uniform regularity](KSRefinement/WilsonCutWindow.lean) bounds their defect in the coarse equation. [The relative gauge estimate](KSRefinement/WilsonWindowStability.lean) propagates the error with a factor independent of the mesh.
5. **Trace.** The [comparison of physical paths](KSRefinement/WilsonPhysicalComparison.lean) preserves the sides of the fine rectangles exactly after blocking. The perimeter estimate and the unit bound on the trace give [the spatial estimate](KSRefinement/WilsonSpatialEstimate.lean). [The main application](KSRefinement/PhysicalSpatialRefinement.lean) discharges the final hypothesis of `refinement_of_spatial`.

## Scope and checks

The observable is the normalized physical Gibbs trace of a finite product of rectangular Wilson loops at fixed positive smoothing times. [The operator product](KSRefinement/WilsonLoopOperators.lean) agrees with multiplication by the product of the individual half-traces. [Model independence](KSRefinement/ModelRefinement.lean) concerns the allowable finite-lattice eigenbasis and kernel choices at fixed physical parameters. [Connected correlations](KSRefinement/PhysicalCumulants.lean) use partitions of the loop positions, allowing repetitions.

The proof does not construct a continuum Gibbs operator or give numerical constants. It does not assert unflowed or dynamical convergence or independence of the refinement sequence. See [the three priority checks](docs/Review.md), the [status guide](docs/Status.md) for the formal scope and the [verification guide](docs/Verification.md) for the build, axiom audit and kernel replay.

## Recent milestones

| Revision | Verified result |
| --- | --- |
| `e7466ba` | Reproducible isolated export, external kernel replays, negative controls and review of kernel fixes. |
| `7149446` | Quadratic heat averaging with a logarithmic bound and control of all even moments. |
| `49508e2` | Exponential covariance decay and the smoothed root-mean-square estimate for each ordered quadratic pair. |
| `9a0bb86` | Full pointwise heat kernel and (T4) estimates with arbitrary mixed derivatives. |
| `7c29d31` | Full spatial covariance (T4) with unrestricted Gaussian pairing on the reconstructed shells. |
| `4a11f91` | Exponential spatial heat rows and the covariance convolution in (T4). |
| `a1adebb` | Improved logarithmic exponent for the same physical trace and limit. |
| `b56be2c` | Physical estimates (L1) and (L2) on one common grid, for all finer levels. |
| `b218265` | Direct type check for (P), dependency check for the eight main proofs and kernel replay. |
| `9e8e99e` | Arbitrary physical realizations and positive finite orders of connected correlations. |
| `51fdb55` | Literal product of multiplication operators, complex trace bounds, basis-free correlation and two-loop covariance. |
| `bf55d6d` | Physical trace refinement from the Wilson comparison, with no further analytic inputs. |
| `008647d` | Comparison of the actual Wilson trajectories for every aligned pair of prepared grids. |
| `3a63b7e`, `b082d54`, `be9123e` | Polynomial regularity bounds, exact transport versus sampling and mesh-independent stability. |
| `1fc200d`, `1281325` | Early comparison through the restart and the blocked fine equation with a quadratic mesh defect. |
| `95e7cbb`, `f1d90c9`, `b46ce8e` | Deterministic comparison criterion, two-grid heat mismatch and uniform product estimates. |
| `1f87280`, `47c4055` | Propagation of residuals and the Taylor expansion in the adjusted gauge. |
| `b9ee58b`, `dc6a61e` | Conditional fluctuation laws for the reconstructed fields and the global small gauge. |
| `1410bfc`, `df0478b` | Physical initial array, unconditional comparison of blocked laws and the short-kernel error bound. |
| `5fa0dcc`, `dcb8aab` | Principal Gaussian block identity and the law for changes in one coefficient layer. |
| `3d35309`, `65c1160`, `aa67fe7` | Nonlinear rate comparison, periodic derivative estimates and localization on the covering lattice. |
| `9e61290`, `50dadf3` | Site formula for the shell coefficients and sufficient grouping for the plaquette margin. |

## Earlier milestones

| Revisions | Result and scope |
| --- | --- |
| `6895f89`, `33d9b28` | The [Gaussian shell expansion](KSRefinement/RegularShell.lean) has a volume-linear order-five error under the derivative, overlap and box hypotheses. The product-density, Stein and Wick arguments use locally checked [Yang–Mills adaptations](docs/ExternalSources.md). |
| `3c0a03c`, `2e56249`, `263ef22` | The [microscopic comparison](KSRefinement/InitialAction.lean) and [grouped integral](KSRefinement/StepIntegral.lean) give the single-step tests from chart data. [`PhysicalParameters.chart_trace`](KSRefinement/ChartTrace.lean) derives (P) with the physical coupling $GL$ from those charts, a regular interaction, successful replay estimates and the stated scalar conditions. |
| `0a79bab`, `688e085`, `31e6ad0` | The [block differential](KSRefinement/ExponentialLinks.lean), [periodic coordinates](KSRefinement/PeriodicDomain.lean) and [integration of tree variables](KSRefinement/RestoreTree.lean) connect the nonlinear map to its linearization. General trial weights retain a tree average. |
| `96055be`, `8d71fd8`, `e004d95` | A finite right inverse and a curl reconstruction yield [uniform matrix estimates](KSRefinement/FlatSystem.lean). [The actual derivatives](KSRefinement/SmoothConstraint.lean) at identity equal the constraint and curl matrices. |
| `1c16dc8`, `750e131`, `37dbf42` | [Termwise Fréchet differentiation](KSRefinement/SmoothDensity.lean) controls the infinite rooted series. A cubic error and polarization identify [the classical Hessian](KSRefinement/ClassicalHessian.lean) with the Gaussian matrix for a regular interaction. |
| `e7743e6`, `5d7a1ce`, `e6c0c67` | A [transported local lift](KSRefinement/TwistedSection.lean) is exact at flat connections on the cover. Compactness, finite range and a two-sided sum estimate give the [periodic Gram gap](KSRefinement/SmallPlaquetteGram.lean), then the [orthogonal right inverse](KSRefinement/NormalSection.lean). |
| `ed110f3`, `e7c2434` | Solution of (5), its derivative and determinant estimates. |
| `dc8f952`, `68a0741`, `787c9f5`, `e2c49af`, `e912fee` | Coarea in logarithmic coordinates, Haar density, disintegration with the cutoff and the conditional fiber-to-trace comparison. |
| `066211f`, `67aaf0c`, `dd911f9`, `f8e3ee0`, `ac23b60`, `6ac6c46` | Constrained Hessian at identity, local derivatives, gradient and uniform Hessian perturbation estimates. |
| `fd9cac5`, `bfd4ca4`, `6eb32e9`, `d0b1f81`, `22e65af` | Minimum from a reference gap, pure-gauge comparison, locality, gap at small curvature on large periods and passage to all periods. |
| `c53b46a`, `1206b69` | Square-root estimates via the Sylvester equation on pairs, smoothness of the Morse average and differential of its positive square root. |
| `91ff67a`, `bda5574`, `e09ea72` | Smooth Morse coordinates, trace logarithms, Gaussian substitution and exact auxiliary probability for events. |
| `0c58eb5`, `7021656`, `a8b8bcd` | Sharp support comparison, exact residual identity and global smooth extension under color symmetry. |
| `07f4ee7`, `db2b226`, `e673564` | Uniform derivative rows for the full perturbation, the trace criterion and the preliminary plaquette margins. |
| `cc55104`, `908ed47`, `2610586`, `35ef7b8`, `2c8697f`, `d63e8f7` | Periodic Gaussian lift, magnetic multiplier, complete Fourier synthesis, exact minimum, uniqueness and stationary equations. |
| `a4b1d77`, `9a92e43`, `de4c316`, `798e069` | Nonlinear multiplier, transport to larger periods, local gradients and the two linearized equations. |
| `4c9666b`, `777d41f` | Exponential comparison with the Gaussian lift and a periodic cutoff preserving a uniform curl bound. |
