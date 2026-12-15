# Lean formalization progress on 15 December 2026

**[PhysicalParameters.spatial_refinement](KSRefinement/PhysicalSpatialRefinement.lean) proves (P) from the physical data.** The last step applies [the deterministic Wilson comparison](KSRefinement/WilsonSpatialEstimate.lean) to the finite stencil verified in [WilsonStencil](KSRefinement/WilsonStencil.lean). See [the detailed argument](docs/WilsonFlow.md#physical-comparison-on-aligned-tori).

## Earlier stages

[`PhysicalParameters.blocked_power`](KSRefinement/PhysicalTrajectory.lean) gives the common-grid total variation bound for every sufficiently large initial time count. For every prescribed minimum group length it chooses a sufficient group. At every sufficiently large level $n$ it supplies two grouped levels $i,j$ satisfying the scale conditions. The two laws blocked to $i$ from $n$ and any $m \ge n$ are within $B e^{-\mathrm{level}(N,n)/32}$ in total variation. The constant can depend on the physical parameters and scale choices.

[`Trajectory.refinement`](KSRefinement/PhysicalTrajectory.lean) uses one remaining input, `Trajectory.Histories`. The latter requires an exceptional-set bound and a uniform comparison for the nonlinear Wilson flow under the actual replayed law. The [spatial criterion](KSRefinement/SpatialRefinementCriterion.lean) now derives this input from a deterministic estimate in §9.

* [PhysicalParameters.refinement_of_spatial](KSRefinement/SpatialRefinementCriterion.lean) reduces (P) to [SpatialFlow.Comparison](KSRefinement/SpatialComparison.lean) for a uniformly bounded finite stencil family. [Joint heat bounds](KSRefinement/StencilPair.lean) supply both grids' linear and quadratic estimates and the mismatch on one event. The remaining tasks are the Wilson stencil identification and the nonlinear comparison. See [the deterministic reduction](docs/Slice.md#reduction-to-the-deterministic-wilson-comparison).

* The [lattice Wilson-flow estimates](docs/WilsonFlow.md) include the exact plaquette equation, preservation of a small maximum plaquette chord, bounds on the first two covariant differences of normalized curvature after positive time, and propagation of ordinary first-difference estimates on short links. [Blocking](KSRefinement/WilsonBlocking.lean) preserves each prescribed rectangle, and the [blocked curvature estimate](KSRefinement/WilsonRectangleSum.lean) is uniform in the integer mesh ratio. These estimates are part of the deterministic argument. The full two-grid comparison remains open.

* [NormalTests](KSRefinement/NormalTests.lean) gives exponential probability bounds with constants independent of the number of normal coordinates for linear and quadratic tests on the entire history. The [moment proof](docs/Slice.md#probability-bounds-from-coefficient-estimates) uses the adapted Gaussian integration by parts and [zero diagonal](KSRefinement/RouteDiagonal.lean) at `e1f4c5d`. [Heat estimates](docs/Slice.md#heat-estimates-for-the-controlled-physical-reconstruction) now control the smoothed arrays and their maxima over all sites and heat times.
* [Trajectory.refinement_of_fields](KSRefinement/FieldComparison.lean) now suffices for (P). Its premise `FieldComparison` asks for a small exceptional set in a product of standard normals and a Wilson estimate on the explicit fields for every allowed initial condition and error sequence. [The full reconstruction](KSRefinement/HeatPhysicalProduct.lean) has the termwise (T1) bound and [the common-time comparison](KSRefinement/MatchUniform.lean) proves (T2) with decay exponent $149/1000$. The joint estimates now handle arbitrary finite stencils with distinct-color factors and one signed first difference.
* At `1f87280`, [RouteResidual](KSRefinement/RouteResidual.lean) proves (T3) with $\|e_i\|_\infty\le C S^{-12/5}r_i^{47/100}$ and [RouteSegment](KSRefinement/RouteSegment.lean) closes the small-field induction uniformly in the number of draws. [SegmentAdvance](KSRefinement/SegmentAdvance.lean) applies these results to the replay in periodic gauges.

* [The restored links](KSRefinement/RestoredInverse.lean) have exact logarithms on a uniform neighborhood. [The perturbed expansion](KSRefinement/RestoredPerturbation.lean) separates the quantile displacement error from the error of replacing the background in the quadratic term.
* [Color equivariance and centering](KSRefinement/ReconstructionCentering.lean) give exact mean zero for the one-step second derivative applied to any pair of linear Gaussian inputs respecting the coordinate half-turns.
* [The joint Taylor polynomial](KSRefinement/ReconstructionTaylor.lean) for each rectangular lattice has a cubic remainder plus an exponentially small finite-volume error. [The linear and quadratic kernels](KSRefinement/ReconstructionRows.lean) satisfy uniform exponentially weighted absolute row bounds. These are single-step estimates in the tree frame. [The adjusted gauge](KSRefinement/AdjustedReplay.lean) and [direct propagation](KSRefinement/RouteConnection.lean) now give exact interpolation at arbitrary depth.
* [Trajectory.refinement_of_normals](KSRefinement/NormalHistories.lean) reduces the remaining input to a rare event for independent normals and a deterministic relation controlling the reconstruction and flowed observables. [TrackingTransfer](KSRefinement/TrackingTransfer.lean) and [TrackingTail](KSRefinement/TrackingTail.lean) prove the probability comparison and charge the clipping and coordinate tails across arbitrary depth.
* [Trajectory.replay_draws](KSRefinement/PhysicalDraws.lean) provides the one-step Gaussian comparison in every admissible small frame on a common set of full replay measure. The [precise scope](docs/Slice.md#conditional-draws-along-the-physical-replay) separates this conditional statement from bounds for the composition of the draws.
* [The conditional law](docs/Slice.md#identifying-the-backward-kernel) of the free links is identified on the replay marginal. The one-step chart applies at positive finite mass and the required support margins.
* [The clipped quantile draw](docs/Slice.md#the-first-derivative-for-the-physical-chart) has a uniform displacement bound for the physical shell. The proof uses exponential locality and half-turn symmetries of the determinant and interaction terms.
* [The replay initial field](docs/Slice.md#initial-field-under-the-physical-replay) is now constructed with a measurable frame and the required bound, uniformly in the finer cutoff.
* [The global small gauge](docs/Slice.md#the-global-small-gauge) is proved for arbitrary periods. The proof gives the round-distance bound of §7 and a chordal form on the physical grids.

* [`Path.short_kernel`](KSRefinement/TrackKernel.lean) proves the uniform short-time expansion of the true physical kernel with a log error bounded by $C(2N^2)(Gau)^5$. It uses the one-link exchange estimate, the solved short characteristic and the period-independent transport bounds. The [microscopic guide](docs/Microscopic.md) gives the derivation and its scope.
* `81ffd1a` proves the transport hierarchy at arbitrary finite order and `f219bbe` extends the solution for the cutoff test. `d8ed849`, `1e527a6` and `12fb83a` prove spatial locality and bounds for the derivatives of the summed amplitudes.
* `b59ccc8` proves exact local summation and gauge invariance of the signed densities and uniform exponential comparison across spacetime boxes.
* [TrackInitial](KSRefinement/TrackInitial.lean) extracts the infinite, canonical, color-invariant tensors and supplies the Taylor segments for every cutoff width. [TrackQuadratic](KSRefinement/TrackQuadratic.lean) proves that the tangent path is the earlier Maxwell signal and its local energy gives the principal quadratic coefficient. This discharges both `WKB.Identified` and `InitialJets` for the same array.
* `3d35309` constructs the trajectory from two local laws and the seed.
* `4be554d` through `dcb8aab` prove the one-step response by comparing classical orders, stationary corrections and the five fluctuation coefficients.
* `da3d8f7` and `5fa0dcc` prove the principal Gaussian identity by signal nesting and periodization. This discharges both local laws.
* [OrbitSteps](KSRefinement/OrbitSteps.lean) and [OrbitStart](KSRefinement/OrbitStart.lean) prove the grouped measure tests and transfer the initial law across weights. The remaining observable estimates are in §§8–9.

## Earlier estimates

Fix a grouping of $k$ binary steps. Let $C_B$ be [the logarithmic hard constraint](KSRefinement/ConstraintMaps.lean) in the free fine coordinates and put $L=DC_B(x)$. The new theorem [`KS.Flat.orthogonal_rows`](KSRefinement/OrthogonalBounds.lean) chooses $r,g,\eta,C>0$ **before** the two periods, the periodic connection $B$ and the base point $x$. It applies when every coarse plaquette has chord distance at most $r$ from the identity and $\|x\|_\infty\le r$. The links may have nontrivial holonomy.

$$
G=LL^{\mathsf T}\ge gI,\qquad
R=L^{\mathsf T}G^{-1},\qquad LR=I,\qquad
P=RL,\qquad K=I-P.
$$

Lean verifies $LKv=0$ and $\|v\|_2^2=\|Kv\|_2^2+\|Pv\|_2^2$. Each of $G^{-1},R,R^{\mathsf T},P,K$ satisfies $\sup_i\sum_j e^{\eta d(i,j)}|A_{ij}|\le C$ in the coarse cell distance. At $x=0$ these are the operators in (5). [`Flat.difference_rows`](KSRefinement/HardRows.lean) also makes the weighted rows and columns of $DC_B(x)-DC_B(0)$ arbitrarily small on a sufficiently small common box.

The [nonlinear constraint](KSRefinement/HardSolution.lean) has a unique solution in the specified ball, with a convergent iteration and a derivative estimate. The [fiber formula](KSRefinement/FiberTrace.lean) connects the exact slice mass to the trace comparison. It retains the tree average for general trial actions.

For a regular interaction, [`KS.Flat.uniform_classical_minimum`](KSRefinement/ReferenceGap.lean) at `22e65af` gives a single choice of constants for all periods, all incoming ratios and every periodic background of sufficiently small plaquette curvature. The [conclusions](KSRefinement/EnergyWell.lean) include a Newton iteration, a stationary point $x$ in the kernel of $P$, uniqueness and quadratic growth on the stated ball, a gap and exponential row bounds for both the Hessian and its Morse average, and the exact energy identity in (8). The constants can depend on $k$. The [sharper curvature theorem](KSRefinement/NonlinearMargin.lean) uses a separate local comparison with the Gaussian minimizer.

## Verified milestones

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

## The nonlinear interior estimate

For fixed $s=2^k$ and every $\varepsilon>0$, [the maximum fine chord](KSRefinement/EquilibriumCurvature.lean) is bounded by $(C(c)s^{-2}+\varepsilon)\delta$ for all sufficiently small coarse curvatures $\delta$, uniformly in the periods and incoming ratio. The leading constant depends on the slab aspect ratio. The threshold may depend on the grouping length, the interaction, and the tolerance. This proves the [margin needed from (7)](docs/Uniformity.md#preliminary-and-repeated-plaquette-margins). The proof uses an arbitrarily small relative error and does not quantify the remainder with the precise logarithmic power in the manuscript.

## The smooth substitution

[`KS.Flat.classical_coordinates`](KSRefinement/ClassicalCoordinates.lean) uses the same classical minimum and constructs the smooth map in (8), with an inverse on a smaller uniform ball. Lean controls both rows and columns of the forward derivative relative to its center and of the inverse derivative. It proves positivity and factorization of the forward determinant.

## From the exact fiber to the trace

The [trace logarithms](KSRefinement/MorseTrace.lean) have uniformly bounded diagonal contributions. The exact [change of density](KSRefinement/SliceIdentity.lean) retains the general tree average. For a color-invariant interaction, the classical term cancels and [the five residual coefficients](KSRefinement/GlobalTilt.lean) extend smoothly to all Gaussian coordinates, with exact agreement on the retained image. Lean supplies the common shell scales, support comparisons, both dimension bounds and the auxiliary probability.

The earlier criterion [`PhysicalParameters.uniform_trace`](KSRefinement/UniformTrace.lean) has the following hypotheses. The direct trajectory theorem above replaces its microscopic input with the proved law comparison.

* A regular interaction with common color conjugation symmetry for its rooted coefficients.
* Microscopic `SeedData` and the exceptional-set and Wilson-flow estimates in `Model.Success`.
* [`Tile.MarginAndLocalization`](KSRefinement/UniformStep.lean) for the prescribed steps. This general formulation allows arbitrary ordered widths.

The more specialized [`PhysicalParameters.localized_trace`](KSRefinement/LocalizedTrace.lean) supplies all margins and derivative estimates for a sufficiently large grouping length. The remaining one-step hypothesis is `Tile.LocalStep`, which asks for localization of the rescaled energy at the next ratio. [`PhysicalParameters.assigned_trace`](KSRefinement/AssignedTrace.lean) derives this from `ShellChart.Matches` for each group length. [`PhysicalParameters.periodic_trace`](KSRefinement/PeriodicTrace.lean) now supplies the background estimates for the stationary assignment and reduces matching to [normalized tensor limits](docs/LoopCoefficients.md#all-six-finite-period-estimates). The construction above now realizes those limits for every compatible seed.

## Derivative estimates

At `c791d8d` the [full value estimate](KSRefinement/TiltValues.lean) for the coefficients is uniform in the lattice dimensions and incoming depth at small curvature. At `bc3a9b5` the [interpolation theorem](KSRefinement/TiltInterpolation.lean) reduces the remaining derivative bound to first-derivative decay for individual roots and unweighted coordinate bounds through order eleven. The [Jacobian of the reconstructed free variables](KSRefinement/GlobalJacobian.lean) has uniform exponential rows and columns on the entire extended domain.

At `07f4ee7` [`Tile.uniform_shell`](KSRefinement/UniformPerturbation.lean) supplies the full derivative estimate. The proof controls each finite order of the Jacobians, Hessians, positive root, inverse coordinates and matrix logarithms. It uses column and row estimates to preserve spatial decay in each differentiated summand. A [common threshold](KSRefinement/UniformStep.lean) applies throughout the physical support for all grouping lengths up to the chosen maximum.

## Intrinsic shell coefficients

The [connected contraction formula](docs/LoopCoefficients.md) identifies all five coefficients of the logarithm at positive variance. Each nonempty word is rooted at its first paired coordinate and depends on gradients of strictly lower-order potentials near zero. [`Tile.physical_formula`](KSRefinement/RootFormula.lean) gives the classical and all five loop sums on the physical support with the rescaling of (13). [`Tile.physical_local_step`](KSRefinement/RootFormula.lean) now allows the remaining localization proof to work directly with these roots. [Distant paired coordinates](KSRefinement/ShellPairTail.lean) have an exponentially small tail. [Comparison between tori](KSRefinement/OutputComparison.lean) reduces all mixed shell derivative comparisons to local scalar estimates. [The scalar estimates](KSRefinement/ShellTermTransfer.lean) and [the resulting exponential comparison](KSRefinement/BoxComparison.lean) now hold at every loop order for small-curvature fields that agree on the common box. The constants are independent of both periods and the incoming ratio. [Gauge invariance](KSRefinement/OutputGauge.lean) of each output site also holds at small curvature for color-invariant inputs. [The stationary reassignment](KSRefinement/ClassicalAssignment.lean) preserves the sum. [The background estimate](KSRefinement/PeriodicDerivatives.lean) has now been established using the subexponential derivative majorant on cubic periods and the exponentially small errors between periods. [The ratio comparison](KSRefinement/RatioOutput.lean) now covers all six arrays on a common range of spatial weights. For each regular incoming family satisfying the stronger comparison and weight conditions at $p$, the one-step output admits every exponent $0<q<p$. The proof compares the Morse maps, their two logarithmic contributions, the hard constraint, Haar and inherited terms, then the normalized contraction sums. [The induction over degrees](KSRefinement/OrbitConstruction.lean) constructs a matching regular trajectory using a compatible seed, the proved Gaussian identity and the proved non-Gaussian response identity. [The coefficient guide](docs/LoopCoefficients.md#constructing-the-trajectory-from-two-local-laws) states the assumptions and describes how the induction uses the positive margin above $1/8$.

## Verification

The latest project-wide audit is recorded in [the verification guide](docs/Verification.md). It found only `propext`, `Quot.sound` and `Classical.choice`. The guide explains how to reproduce the checks and how to read conditional results.
