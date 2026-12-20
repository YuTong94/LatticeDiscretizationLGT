# Reviewing the three priority checks

Section 12 of the [original draft](MathematicalChanges.md) singles out three places to check. The following are entry points into the proof of [`KS.PhysicalParameters.theorem_P`](../KSRefinement/PhysicalTraceBounds.lean). Names are relative to `KS`. The library sometimes proves a different intermediate estimate that suffices for the same conclusion.

For the additional real-time result, the key checks are [the uniform choice of the time grid and increment constants](RealTime.md#time-regularity), [the placement of the common coefficients before either Hilbert space](RealTime.md#the-common-sample-proof-used-by-the-main-theorem) and [the sign, order and scope of Theorem 1.2](StatementAudit.md#theorem-12-real-time-spatial-refinement). The new §12 of the paper gives the continuation proof.

## One cell and one coefficient in (14)–(17)

Stationarity of the sum of the fine energies does not imply stationarity at one fine site. Let $x$ be the actual center and $x_0$ the center for the quadratic reference. At site $i$ the Lean calculation uses

$$
 E_i(x)-D E_{2,i}(x_0)[x-x_0].
$$

* [`Tile.ShellChart.sum_slope`](../KSRefinement/ClassicalSlope.lean) shows that the subtracted terms sum to zero. [`corrected_difference`](../KSRefinement/StationaryOrder.lean) controls the change at an individual site. In degree $r\ge 3$, the center shift has order $r-1$ and the coefficient of the uncancelled linear term has order two. Its product with the shift has order at least $r+1$.
* [`cube_response`](../KSRefinement/CubeResponse.lean) identifies the retained response at finite period. [`transport_limit`](../KSRefinement/TransportTangent.lean) and [`quadratic_limit`](../KSRefinement/GaussianStep.lean) take the limits for the transported layer and the principal Gaussian part. This is a local coefficient identity in §4.
* [`Rooted.Hierarchy.exact_product`](../KSRefinement/DiagonalProduct.lean#L38) composes the lifts along the whole descendant path. Only then does [`depth`](../KSRefinement/DiagonalProduct.lean#L68) take a norm. Its prefactor depends on the decay weight and degree and is independent of path length. [`Iteration.triangularComparison`](../KSRefinement/Iteration.lean) applies the product estimate. Weight changes between the finitely many coefficient layers are documented in [the coefficient guide](LoopCoefficients.md#changing-weights-and-realizing-a-trajectory).

## One tiling for the earlier event in (R3)

The measure throughout the reflection argument is the unrestricted exact slab law.

1. [`Model.reflection_positive`](../KSRefinement/KSReflection.lean) and [`Model.reflections`](../KSRefinement/ExactBoard.lean) supply reflection positivity and the corresponding boards for a whole route. The stand-alone (R3) inequality is `Model.R3` in the same file.
2. [`Tile.Layout.contains_shift` and `special_injective`](../KSRefinement/ExceptionalCell.lean) place the exceptional tile and show that reflected copies have distinct indices. [`Tile.Layout.grouping`](../KSRefinement/MixedBoard.lean) uses that injection into a single earlier layout. Its other fields certify coverage of the ordinary tiles and the reflection patterns.
3. [`Chessboard.Grouping.mixed`](../KSRefinement/MixedHistory.lean#L214) applies the subset bound to the image of this injection. The image carries no repeated tile factors. `Chessboard.BoardHistory.history` in the same file handles first failure. No reflection positivity of a conditioned law is used.

## Unrestricted normals and spatial averaging in (T3)–(T4)

* [`Tile.Route.flatten_preserves`](../KSRefinement/RouteNormalLaw.lean) identifies the joint draws with one product of standard normals. [`ColorForm.diagonal`](../KSRefinement/RouteDiagonal.lean) removes same-color diagonal terms, including the internal contraction of each quadratic form. [`bracket_moment`](../KSRefinement/BracketMoment.lean) checks this cancellation for the product of the two differently colored linear fields.
* After restriction to a spatial slice, the [matrix estimates](Slice.md#absolute-sums-on-a-spatial-slice) use both absolute column sums and row bounds. [`Profile.smooth` and `Profile.square`](../KSRefinement/AveragingProfile.lean) gain $\min(1,p/U)^2$ in squared row norm for a shell of spacing $p$ smoothed at length $U$. [The product estimate](../KSRefinement/SmoothedProduct.lean) handles the extra spatial average in the quadratic flow term. This proof obtains the needed variance gain directly. [The full shell estimate](Slice.md#the-full-shell-covariance-estimate-t4) proves (T4) separately for the actual linear reconstruction, including the unsmoothed input covariance bound. The [quadratic estimate](Slice.md#covariance-of-the-quadratic-reconstruction) keeps both cross-pairings and the full spatial decay, including at equal input scales.
* [`Shell.Chaos.quadratic_even`](../KSRefinement/QuadraticMoments.lean) gives the moment bound under the unrestricted law. [`Tile.Route.pair_data_uniform`](../KSRefinement/StencilPair.lean) selects one exceptional event for the heat and mismatch tests. [`Trajectory.tracking_bound`](../KSRefinement/PhysicalTracking.lean) transfers the estimate to the reconstruction. The order of these operations avoids taking Gaussian moments under a regularity constraint.

See also [the spatial estimates](Slice.md), [the deterministic comparison](WilsonFlow.md) and [verification instructions](Verification.md).
