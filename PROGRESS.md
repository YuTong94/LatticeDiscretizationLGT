# Lean formalization progress on 15 December 2026

**Lean proves uniform derivative bounds for the five explicit shell coefficients from interaction regularity. The exact normalized trial fiber integral agrees with a restricted Gaussian shell under the symmetry and central plaquette margin hypotheses. The spatial refinement claim (P) remains conditional.** See [the manuscript](manuscript/KS_spatial_refinement_revised.tex) and the [proof status](docs/Status.md).

## Where the proof stands

Fix a grouping of $k$ binary steps. Let $C_B$ be [the logarithmic hard constraint](KSRefinement/ConstraintMaps.lean) in the free fine coordinates and put $L=DC_B(x)$. The new theorem [`KS.Flat.orthogonal_rows`](KSRefinement/OrthogonalBounds.lean) chooses $r,g,\eta,C>0$ **before** the two periods, the periodic connection $B$ and the base point $x$. It applies when every coarse plaquette has chord distance at most $r$ from the identity and $\|x\|_\infty\le r$. The links may have nontrivial holonomy.

$$
G=LL^{\mathsf T}\ge gI,\qquad
R=L^{\mathsf T}G^{-1},\qquad LR=I,\qquad
P=RL,\qquad K=I-P.
$$

Lean verifies $LKv=0$ and $\|v\|_2^2=\|Kv\|_2^2+\|Pv\|_2^2$. Each of $G^{-1},R,R^{\mathsf T},P,K$ satisfies $\sup_i\sum_j e^{\eta d(i,j)}|A_{ij}|\le C$ in the coarse cell distance. At $x=0$ these are the operators in (5). [`Flat.difference_rows`](KSRefinement/HardRows.lean) also makes the weighted rows and columns of $DC_B(x)-DC_B(0)$ arbitrarily small on a sufficiently small common box.

The [nonlinear constraint](KSRefinement/HardSolution.lean) has a unique solution in the specified ball, with a convergent iteration and a derivative estimate. The [fiber formula](KSRefinement/FiberTrace.lean) connects the exact slice mass to the trace comparison. It retains the tree average for general trial actions.

For a regular interaction, [`KS.Flat.uniform_classical_minimum`](KSRefinement/ReferenceGap.lean) at `22e65af` gives a single choice of constants for all periods, all incoming ratios and every periodic background of sufficiently small plaquette curvature. The [conclusions](KSRefinement/EnergyWell.lean) include a Newton iteration, a stationary point $x$ in the kernel of $P$, uniqueness and quadratic growth on the stated ball, a gap and exponential row bounds for both the Hessian and its Morse average, and the exact energy identity in (8). The constants can depend on $k$. The bound $O_k(\delta)$ for the free coordinates alone does not establish the improved $s^{-2}$ curvature estimate (7).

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

## The smooth substitution

[`KS.Flat.classical_coordinates`](KSRefinement/ClassicalCoordinates.lean) uses the same classical minimum and constructs the smooth map in (8), with an inverse on a smaller uniform ball. Lean controls both rows and columns of the forward derivative relative to its center and of the inverse derivative. It proves positivity and factorization of the forward determinant.

## From the exact fiber to the trace

The [trace logarithms](KSRefinement/MorseTrace.lean) have uniformly bounded diagonal contributions. The exact [change of density](KSRefinement/SliceIdentity.lean) retains the general tree average. For a color-invariant interaction, the classical term cancels and [the five residual coefficients](KSRefinement/GlobalTilt.lean) extend smoothly to all Gaussian coordinates, with exact agreement on the retained image. Lean supplies the common shell scales, support comparisons, both dimension bounds and the auxiliary probability.

The criterion [`PhysicalParameters.uniform_trace`](KSRefinement/UniformTrace.lean) proves (P) under the following remaining hypotheses.

* A regular interaction with common color conjugation symmetry for its rooted coefficients.
* Microscopic `SeedData` and the exceptional-set and Wilson-flow estimates in `Model.Success`.
* [`Tile.MarginAndLocalization`](KSRefinement/UniformStep.lean) for the prescribed steps. This requires the fine plaquette margin at the minimum and localization of the rescaled energy. See the [uniformity guide](docs/Uniformity.md) for the current bounds.

The more specialized [`PhysicalParameters.grouped_trace`](KSRefinement/GroupedTrace.lean) chooses the microscopic threshold and proves the preliminary margins uniformly. The remaining margin requirement is now a [single full-group curvature gain](KSRefinement/PreliminaryMargin.lean). Localization is still required at every grouped step.

## Derivative estimates

At `c791d8d` the [full value estimate](KSRefinement/TiltValues.lean) for the coefficients is uniform in the lattice dimensions and incoming depth at small curvature. At `bc3a9b5` the [interpolation theorem](KSRefinement/TiltInterpolation.lean) reduces the remaining derivative bound to first-derivative decay for individual roots and unweighted coordinate bounds through order eleven. The [Jacobian of the reconstructed free variables](KSRefinement/GlobalJacobian.lean) has uniform exponential rows and columns on the entire extended domain.

At `07f4ee7` [`Tile.uniform_shell`](KSRefinement/UniformPerturbation.lean) supplies the full derivative estimate. The proof controls each finite order of the Jacobians, Hessians, positive root, inverse coordinates and matrix logarithms. It uses column and row estimates to preserve spatial decay in each differentiated summand. A [common threshold](KSRefinement/UniformStep.lean) applies throughout the physical support for all grouping lengths up to the chosen maximum.

## Verification

The project-wide audit including `uniform_shell` and `grouped_trace` examined **14,423 safe declarations** in **810 modules**, including **10,054 theorem entries**. It found only `propext`, `Quot.sound` and `Classical.choice`. The [verification guide](docs/Verification.md) explains how to reproduce the checks and how to read conditional results.
