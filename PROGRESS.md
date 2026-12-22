# Lean formalization progress

## Publication revision

The [paper](paper/KS_spatial_refinement.pdf) proves both equal-time (P) and real-time (RT) spatial refinement. [Theorem 1.2](KSRefinement/RealTime.lean#L38) allows arbitrary real measurement times in a fixed product order. One continuous complex limit works on every bounded time box. Both comparisons use $1+\lfloor m/2\rfloor$ successive logarithms for $m$ insertions. At a common real time the original single-logarithm result applies.

[Section 10](paper/sections/10-comparison.tex) closes the equal-time comparison. [Section 11](paper/sections/11-euclidean.tex) derives Euclidean estimates for several slices and short increments. [Section 12](paper/sections/12-real-time.tex) transfers them to arbitrary real times. The [proof guide](docs/RealTime.md) compares the checked arguments with the research note `KS_real_time.tex`. The optional response argument from §11 of the original draft remains outside the paper.

## Verification status

The [Lean 4.37.1 audit](docs/Verification.md#lean-4371-verification-results) covered 27,579 safe declarations in 1,739 project modules. Kernel replay checked 27,527 declarations, including all 20,162 theorem entries. The 38 original selections and the three real-time proofs passed the checks for independence of the archived response argument. The only axioms encountered were `propext`, `Quot.sound` and `Classical.choice`.

Lean 4.37.1, Nanoda 0.4.31 and the bundled `leanchecker-paranoid` accepted the [real-time export](docs/KernelChecks.md#lean-4371-export). All 102,761 declarations matched the compiled terms, including dependencies. All 1,936 manuscript citations appear in the manifest.

On the earlier proof at `fa2931a`, [Lean 4.36.0 and Nanoda 0.4.17](docs/KernelChecks.md#final-proof-and-revised-paper) accepted the same export of 89,443 declarations, including 67,287 theorems with dependencies. Lean’s bundled checker also accepted the export. The [structural comparison](docs/KernelChecks.md#comparing-terms-with-the-compiled-project) matched all declarations to the pinned build and detected both type-correct alterations of a control. The external manifest matched all 1,733 manuscript citations.

The [typeset paper](paper/KS_spatial_refinement.pdf) retains the archived wording and displays of (P). The [correspondence](docs/Correspondence.md) links 309 labels to 1,936 distinct declarations at their source identifiers. It includes 1,834 theorems, 26 structure fields and 76 other declarations. The two dependency sets share 1,513 citations. Of the rest, 17 occur only in the proof of (P), 150 only in the proof of (RT) and 256 are checked separately. [The manuscript audit](paper/verify.sh) checks all cited dependencies for unexpected axioms and use of the archived response argument. The build and [text-layer check](paper/check_pdf.py) cover the full manuscript.

## Results on 16 December 2026 UTC

[The conditional comparison and the failure estimate](KSRefinement/PaperHistory.lean#L97) now share a grouping, an ordinary cutoff and a preliminary cutoff. Both conditional output laws are probability measures. The full first-failure exponent $1/50$ holds uniformly over every finer microscopic level, including the case without a blocking step. The total variation estimate uses the original physical spacings.

The [statement guide](docs/StatementAudit.md) reviewed (P) and the seven intermediate statements of that revision, including the separate domains of the locality and derivative estimates in §2. [The mathematical change log](docs/MathematicalChanges.md) records the scope of the new formulations. The proof keeps the original model and both rates. The physical theorem requires no remaining mathematical estimates as assumptions.

## Results on 15 December 2026

[The change of length units](KSRefinement/PaperUnits.lean) identifies the complete slab laws and the normalized thermal correlations at every level. The equation for the transfer kernel scales with $L$ and the equation for the spatial flow with $L^2$. This verifies the use of the unit square in the proof while keeping all physical parameters in (P).

[Haar probability in the matrix representation](KSRefinement/PaperHaar.lean) and the [ordered product of flowed links](KSRefinement/PaperLink.lean) are now checked explicitly. The two-dimensional trace of each loop gives the physical multiplication operator, and the Hilbert space trace is taken after composing these operators with the Gibbs operator. The [contour check](KSRefinement/PaperContour.lean) permits signed integer lifts of base coordinates with a single choice of representative for every refinement.

**The dyadic spatial refinement estimate (P) is proved from the physical data.** [`KS.PhysicalParameters.theorem_P`](KSRefinement/PhysicalTraceBounds.lean) states the two inequalities of §1.3 in complex norm with exponent $10^{-11}$. Its constants precede the two cutoff levels and the two basis choices. [`correlation_refinement`](KSRefinement/PhysicalCorrelations.lean) gives the Cauchy property, both bounds and absolute summability without a basis argument.

[A sharper choice of terminal grid](docs/Comparison.md#a-sharper-logarithmic-exponent) gives the exponent $5\cdot 10^{-10}$ for the same normalized trace and limit. [The joint comparison](KSRefinement/PhysicalComparisonBounds.lean) verifies both estimates of §10 at once, uniformly in all finer levels.

[The spatial covariance estimate (T4)](docs/Slice.md#the-full-shell-covariance-estimate-t4) is also verified on the unrestricted Gaussian histories for any regular interaction and positive coupling. It includes both the gain on the spatial slice and decay with separation.

There are no additional mathematical estimates assumed in these results. Section 11 is outside the main argument. The [theorem index](docs/TheoremIndex.md) retains earlier conditional formulations, including the separate response criterion. The supplied manuscript remains unchanged.

[The quadratic reconstruction](docs/Slice.md#summing-the-quadratic-reconstruction) now has the single logarithm of §8 after heat averaging. The bound holds for all even moments and all fixed orders of spatial differences and time derivatives.

The [independent checks](docs/KernelChecks.md) with Lean 4.36.0 and Nanoda 0.4.17 accepted 89,408 declarations, including 67,256 theorems, at `72fd914`. All 1,694 citations at `4cc2384` occurred in the export. The [term comparison](tools/term-check/Compare.lean) matched the original types, proof bodies, definitions and recursor rules. It rejected the two altered controls even though their modified proofs were valid.

[The paper statement](KSRefinement/PaperStatement.lean) now quantifies directly over the physical inputs and arbitrary numerator and denominator bases. [The model audit](docs/ModelAudit.md) and [mathematical change log](docs/MathematicalChanges.md) record the Pauli, trace, Hamiltonian and Wilson flow calculations and the distinction between machine checks and interpretation.

[The reflection argument](docs/Comparison.md#reflection-with-bounded-functions) now covers bounded complex observables and finite families of labels on rectangular boards with three arbitrary even tile counts.

[The physical first-failure estimate (R4)](docs/Comparison.md#uniform-first-failure-through-every-tested-level) retains the power $1/50$ in the exponential, uniformly in all microscopic levels down to the terminal mesh. It tests the actual raw plaquettes and includes the zero-step case.

The [Gaussian interpolation](docs/Gaussian.md#localization-composition-and-cutoff-comparison) now gives (G3) for every Hölder exponent strictly between zero and one on each enlarged cell. Exact composition (G4) holds on all bounded inputs, with absolute convergence on the cover.

[The uniform logarithmic kernel estimate (K1)](docs/Microscopic.md#every-finite-transport-order) now holds at any prescribed finite order. The pinned build, term comparison and external replays include this result.

The [Haar calculation](docs/ModelAudit.md#haar-probability-and-short-time-units) proves the numerical factor $16\pi^2$ on every link. [Paper.K1](KSRefinement/PaperSlab.lean) gives the kernel estimate with the explicit prefactor and a closed endpoint bound.

The [global action gap](docs/Microscopic.md#why-the-phase-is-a-minimum) also holds for [all finite-energy curves](docs/Microscopic.md#finite-energy-paths), even against competitors that leave the chart. [Paper.K1_global](KSRefinement/PaperMinimum.lean) combines this minimum with (K1) on one endpoint window.

## How the last estimates fit together

1. **Initial data and blocking.** [The short-slab calculation](docs/Microscopic.md#identifying-the-initial-tensors) identifies the physical Taylor data. The [trajectory](KSRefinement/PhysicalTrajectory.lean) has a matched interaction, all required grouped estimates and the uniform total variation comparison on an intermediate grid.
2. **Reconstruction.** [The draw laws](KSRefinement/PhysicalDraws.lean) couple the conditional fluctuations to independent normals. [The residual bound](KSRefinement/RouteResidual.lean) and the [two-grid heat estimates](KSRefinement/StencilPair.lean) control the spatial data on a single event. The event works for every controlled reconstruction of those draws.
3. **Early Wilson times.** [The Wilson stencil](KSRefinement/WilsonStencil.lean) has a uniform coefficient bound and the required separation of colors. [The early comparison](KSRefinement/WilsonTwoGrids.lean) controls the difference between the sampled fine logarithms and the coarse logarithms up to a fixed positive time chosen from the data bound.
4. **Restart and stability.** [Exact blocking](KSRefinement/WilsonSampleSide.lean) replaces the sampled links with the corresponding fine transports. [Uniform regularity](KSRefinement/WilsonCutWindow.lean) bounds their defect in the coarse equation. [The relative gauge estimate](KSRefinement/WilsonWindowStability.lean) propagates the error with a factor independent of the mesh.
5. **Trace.** The [comparison of physical paths](KSRefinement/WilsonPhysicalComparison.lean) preserves the sides of the fine rectangles exactly after blocking. The perimeter estimate and the unit bound on the trace give [the spatial estimate](KSRefinement/WilsonSpatialEstimate.lean). [The main application](KSRefinement/PhysicalSpatialRefinement.lean) discharges the final hypothesis of `refinement_of_spatial`.
6. **Euclidean times.** [The exact multiple-insertion trace](KSRefinement/RealTime/FullTransfer.lean) permits coincident slices and a total gap of $\beta$. [The common grid](KSRefinement/RealTime/CommonGrid.lean) controls the difference between levels. [The increment estimate](KSRefinement/RealTime/Increment.lean) controls a loop on two nearby slices of one lattice.
7. **Real times.** [The same Euclidean samples](KSRefinement/RealTime/EndpointSamples.lean) approximate both ends on both lattices. [The induction](KSRefinement/RealTime/SampleRate.lean) loses one logarithm per pair. [The limit proof](KSRefinement/RealTime/Result.lean) keeps the same bound on every bounded time box.

## Scope and checks

The observable is the normalized physical Gibbs trace of a finite product of rectangular Wilson loops at fixed positive smoothing times. At equal times [the operator product](KSRefinement/WilsonLoopOperators.lean) agrees with multiplication by the product of the individual half-traces. [Model independence](KSRefinement/ModelRefinement.lean) concerns the allowable finite-lattice eigenbasis and kernel choices at fixed physical parameters. [Equal-time connected correlations](KSRefinement/PhysicalCumulants.lean) use partitions of the loop positions, allowing repetitions. At different times the [Heisenberg operators](KSRefinement/RealTime.lean#L24) stay in list order, regardless of the order of the measurement times.

The proof does not construct a continuum Gibbs operator or give numerical constants. Zero spatial flow time, a continuum Hamiltonian and independence of the refinement sequence remain open. See [the three priority checks](docs/Review.md), the [status guide](docs/Status.md) for the formal scope and the [verification guide](docs/Verification.md) for the build, axiom audit and kernel replay.

## Recent milestones

| Revision | Verified result |
| --- | --- |
| `22ccb65` | Ordered real-time convergence, stationary diagonal, arbitrary-product scalar continuation and spectral two-point proof. |
| `eda7870` | Migration to Lean and Mathlib 4.37.1. |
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
