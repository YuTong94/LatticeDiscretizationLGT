# Lean formalization progress on 14 December 2026

**The constraint Gram gap and orthogonal splitting are verified at small plaquette curvature. The spatial refinement claim (P) is still conditional.** Work paused after the linear estimates for equation (5) of [the manuscript](manuscript/KS_spatial_refinement_revised.tex). The last verified mathematical commit is `e6c0c67` on `main`. The starting revision for this session was `cd5cc7a`.

## Where the proof stands

Fix a grouping of $k$ binary steps. Let $C_B$ be [the logarithmic hard constraint](KSRefinement/ConstraintMaps.lean) in the free fine coordinates and put $L=DC_B(x)$. The new theorem [`KS.Flat.orthogonal_rows`](KSRefinement/OrthogonalBounds.lean) chooses $r,g,\eta,C>0$ **before** the two periods, the periodic connection $B$ and the base point $x$. It applies when every coarse plaquette has chord distance at most $r$ from the identity and $\|x\|_\infty\le r$. The links may have nontrivial holonomy.

$$
G=LL^{\mathsf T}\ge gI,\qquad
R=L^{\mathsf T}G^{-1},\qquad LR=I,\qquad
P=RL,\qquad K=I-P.
$$

Lean verifies $LKv=0$ and $\|v\|_2^2=\|Kv\|_2^2+\|Pv\|_2^2$. Each of $G^{-1},R,R^{\mathsf T},P,K$ satisfies $\sup_i\sum_j e^{\eta d(i,j)}|A_{ij}|\le C$ in the coarse cell distance. At $x=0$ these are the operators in (5). [`Flat.difference_rows`](KSRefinement/HardRows.lean) also makes the weighted rows and columns of $DC_B(x)-DC_B(0)$ arbitrarily small on a sufficiently small common box.

The Gram matrix measures independence of the constraints. The energy Hessian has a different role. Its projected gap has been identified for the classical trial energy **at identity** under the regular-interaction hypothesis. Positivity near the constrained minimum on nonflat backgrounds remains open.

## Verified milestones

| Revisions | Result and scope |
| --- | --- |
| `6895f89`, `33d9b28` | The [Gaussian shell expansion](KSRefinement/RegularShell.lean) has a volume-linear order-five error under the derivative, overlap and box hypotheses. The product-density, Stein and Wick arguments use locally checked [Yang–Mills adaptations](docs/ExternalSources.md). |
| `3c0a03c`, `2e56249`, `263ef22` | The [microscopic comparison](KSRefinement/InitialAction.lean) and [grouped integral](KSRefinement/StepIntegral.lean) give the single-step tests from chart data. [`PhysicalParameters.chart_trace`](KSRefinement/ChartTrace.lean) derives (P) with the physical coupling $GL$ from those charts, a regular interaction, successful replay estimates and the stated scalar conditions. |
| `0a79bab`, `688e085`, `31e6ad0` | The [block differential](KSRefinement/ExponentialLinks.lean), [periodic coordinates](KSRefinement/PeriodicDomain.lean) and [integration of tree variables](KSRefinement/RestoreTree.lean) connect the nonlinear map to its linearization. General trial weights retain a tree average. |
| `96055be`, `8d71fd8`, `e004d95` | A finite right inverse and a curl reconstruction yield [uniform matrix estimates](KSRefinement/FlatSystem.lean). [The actual derivatives](KSRefinement/SmoothConstraint.lean) at identity equal the constraint and curl matrices. |
| `1c16dc8`, `750e131`, `37dbf42` | [Termwise Fréchet differentiation](KSRefinement/SmoothDensity.lean) controls the infinite rooted series. A cubic error and polarization identify [the classical Hessian](KSRefinement/ClassicalHessian.lean) with the Gaussian matrix for a regular interaction. |
| `e7743e6`, `5d7a1ce`, `e6c0c67` | A [transported local lift](KSRefinement/TwistedSection.lean) is exact at flat connections on the cover. Compactness, finite range and a two-sided sum estimate give the [periodic Gram gap](KSRefinement/SmallPlaquetteGram.lean), then the [orthogonal right inverse](KSRefinement/NormalSection.lean). |

## Next mathematical step

Specialize the existing [fixed-point lemmas](KSRefinement/Constraint.lean) to the physical constraint. With $L=DC_B(0)$ and the corresponding $R,P,K$, the target is the interior solution of

$$
z=Ky-R\bigl(C_B(z)-Lz\bigr).
$$

1. Identify the derivative of the lifted remainder with $R(DC_B(z)-L)$. Combine `Flat.orthogonal_rows` and `Flat.difference_rows` at a common exponent and choose a contraction constant below one.
2. Use [`Cube.ref_error`](KSRefinement/ReferenceBlock.lean) and the logarithm bound to control $RC_B(0)$. Choose the curvature and input radii small enough for the strict margin in `Decay.solve_constraint`.
3. Apply `Decay.constraint_derivative` and `Decay.solve_constraint`. Use [`Cube.box_iff`](KSRefinement/ConstraintBox.lean) to recover the exact group equation from the logarithmic equation.

Beyond this step, the physical [`Tile.Charts`](KSRefinement/ChartRules.lean) still require the microscopic transport estimates, the change of variables with its coarea and Haar factors, and the localized energy and coefficient estimates. The interacting sources must satisfy [`Interaction.Regular`](KSRefinement/SlabSchedule.lean). The exceptional-set and Wilson-flow comparison in [`Model.Success`](KSRefinement/ReplayObservation.lean) remains separate. See the [proof status](docs/Status.md) and [uniformity guide](docs/Uniformity.md).

## Verification

At `e6c0c67`, `bash verify.sh` passed with Lean 4.19.0 and the pinned Mathlib. The audit examined **11,975 safe declarations** in **601 modules**, including **8,293 theorem entries**. It found only `propext`, `Quot.sound` and `Classical.choice`. The [verification guide](docs/Verification.md) explains how to reproduce the checks and how to read conditional results.
