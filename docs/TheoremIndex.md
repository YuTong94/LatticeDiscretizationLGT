# Additional theorem index

The [main result](../KSRefinement/PhysicalSpatialRefinement.lean) uses the physical parameters and a list of rectangles. The [trace bounds](../KSRefinement/PhysicalTraceBounds.lean) give the explicit estimates in §1.3. This index records the scopes of earlier results, including alternative conditional reductions. A hypothesis in one of these reductions is local to that theorem. See the [status guide](Status.md) for the sequence of proofs used for (P).

## Construction and spatial estimates

| Status | Lean declaration | Scope |
| --- | --- | --- |
| Verified from physical parameters | [`KS.PhysicalParameters.theorem_P_sharper`](../KSRefinement/PhysicalSharperRate.lean) | Both physical trace bounds with exponent $5\cdot10^{-10}$. |
| Verified from physical parameters | [`KS.PhysicalParameters.comparison_bounds`](../KSRefinement/PhysicalComparisonBounds.lean) | Simultaneous law and observable errors of §10 on the physical grids. |
| Verified from physical parameters | [`KS.PhysicalParameters.spatial_refinement`](../KSRefinement/PhysicalSpatialRefinement.lean) | Proves convergence, both rates and both absolute summability statements in `RefinementBound`. |
| Verified from physical parameters | [`KS.PhysicalParameters.model`](../KSRefinement/PhysicalExistence.lean#L60) | Constructs the physical spectrum and positive heat kernel at each dyadic spacing. |
| Verified from physical parameters | [`exact_trace` and `subdivision`](../KSRefinement/PhysicalExistence.lean#L73) | The trace denominator is positive. The normalized trace equals a Euclidean expectation. The time-zero law is independent of the positive initial time count. |
| Verified for periodic backgrounds with small plaquettes | [`KS.Flat.orthogonal_rows`](../KSRefinement/OrthogonalBounds.lean) | Gives the Gram gap and exponential bounds for the orthogonal right inverse and projections, uniformly in both periods. |
| Verified for periodic backgrounds with small plaquettes | [`KS.Flat.hard_solution`](../KSRefinement/HardSolution.lean) | Solves the nonlinear constraint (5) in a uniform box. |
| Conditional on interaction regularity | [`KS.Flat.uniform_classical_minimum`](../KSRefinement/ReferenceGap.lean) | Constructs the classical minimum with uniform spectral bounds and the energy identity (8) at small curvature. |
| Conditional on interaction regularity | [`KS.Flat.classical_coordinates`](../KSRefinement/ClassicalCoordinates.lean) | Gives the smooth substitution (8), a uniform inverse domain and the positive forward determinant. |
| Verified for short aspect and nearby endpoints | [`Path.short_kernel`](../KSRefinement/TrackKernel.lean) | Bounds the log error of the explicit fourth-order approximation by $C(2N^2)(Gau)^5$ uniformly in the spatial period. See the [microscopic proof](Microscopic.md). |
| Verified for all periods | [`Path.uniform_test`](../KSRefinement/TrackUniform.lean) | Proves transport, derivative and one-link oscillation bounds on a common short chart. |
| Verified for sufficiently short aspect | [`Path.initial_orbit`](../KSRefinement/TrackQuadratic.lean) | Gives a canonical, color-invariant initial array with the prescribed principal Gaussian part and the microscopic comparison for the true law. |
| Verified from physical parameters | [`PhysicalParameters.blocked_power`](../KSRefinement/PhysicalTrajectory.lean) | Bounds total variation on a common grid by $B e^{-\mathrm{level}(N,n)/32}$ uniformly over all finer cutoffs, for every sufficiently large initial time count. |
| Verified for the physical trajectory | [`Trajectory.replay_draws`](../KSRefinement/PhysicalDraws.lean) | Gives the conditional Gaussian comparison in every admissible small gauge under the replay marginal, for all steps simultaneously. |
| Verified on coupled paths with the stated initial and draw bounds | [`Segment.t3`](../KSRefinement/RouteResidual.lean) | The small-field induction gives the error in (T3) uniformly over the number of scales. |
| Verified for controlled reconstructions | [`Route.physical_product_uniform`](../KSRefinement/HeatPhysicalProduct.lean) and [`Route.match_uniform_power`](../KSRefinement/MatchUniform.lean) | [Uniform heat estimates](Slice.md#heat-estimates-for-the-controlled-physical-reconstruction) for a fixed pair of spatial readouts and [the two-grid comparison (T2)](Slice.md#the-full-common-time-estimate-t2). |
| Verified for every finite stencil of the prescribed form | [`Route.pair_data_uniform`](../KSRefinement/StencilPair.lean) | Controls (H1) on both lattices and the mismatch (T2) on a single event, uniformly over controlled reconstructions. |
| Verified for the lattice Wilson flow | [`WilsonHeat.physical_regularity`](../KSRefinement/WilsonRegularity.lean) | [Curvature smoothing and propagation of short-link bounds](WilsonFlow.md) with constants independent of the mesh under the stated initial bounds. |
| Verified for the Wilson stencil | [`SpatialFlow.Local.spatial_estimate`](../KSRefinement/WilsonSpatialEstimate.lean) | Completes the [deterministic comparison](WilsonFlow.md#completing-the-deterministic-estimate) on aligned grids. |

## Intermediate and alternative reductions

| Status | Lean declaration | Scope |
| --- | --- | --- |
| General reduction using [deterministic Wilson comparison](Slice.md#reduction-to-the-deterministic-wilson-comparison) | [`PhysicalParameters.refinement_of_spatial`](../KSRefinement/SpatialRefinementCriterion.lean) | Proves (P) given a uniformly bounded choice of stencils and the nonlinear estimate on the resulting spatial data. |
| Conditional on the [spatial estimates and Wilson comparison](Slice.md#wilson-comparison-on-explicit-fields) | [`Trajectory.refinement_of_fields`](../KSRefinement/FieldComparison.lean) | The input concerns explicit fields of independent normals with controlled residuals. |
| Conditional on a normal event and deterministic tracking | [`Trajectory.refinement_of_normals`](../KSRefinement/NormalHistories.lean) | Bounds the clipping and coordinate tails at arbitrary depth. The [slice and flow estimates](Slice.md#passing-to-a-joint-normal-event) are proved later in the argument. |
| Conditional on successful histories | [`Trajectory.refinement`](../KSRefinement/PhysicalTrajectory.lean) | Proves (P) given the exceptional-set and Wilson-flow estimates on the constructed replay law. |
| Verified for compatible initial jets | [`InitialJets.build_orbit`](../KSRefinement/GaussianStep.lean) | Constructs a regular trajectory with both one-step identities and the prescribed input tensors. |
| Conditional on the microscopic law estimate for compatible jets | [`start_power`](../KSRefinement/OrbitTrace.lean) | Proves the common-grid total variation bound for the blocked physical laws. |
| Conditional on that microscopic estimate and successful histories | [`orbit_trace`](../KSRefinement/OrbitTrace.lean) | Proves (P) for a sufficiently large grouping length. |
| Conditional on `Construction` | [`trace_refinement`](../KSRefinement/PhysicalExistence.lean#L84) | Uses the coefficient comparison, regular laws and reconstructed observables. |
| Conditional on single-step comparisons and successful histories | [`replay_trace`](../KSRefinement/ReplayLimit.lean) | Specializes the coefficient argument to the actual blocking maps and constructed backward laws. |
| Conditional on chart data, a regular interaction and successful histories | [`chart_trace`](../KSRefinement/ChartTrace.lean) | Derives the single-step comparisons from microscopic and grouped chart estimates at coupling $GL$. |
| Conditional on microscopic data, a regular interaction, fiber expansions and successful histories | [`fiber_trace`](../KSRefinement/FiberTrace.lean) | Uses the exact disintegration of the trial weights, including their tree averages. |
| Conditional on interaction regularity | [`KS.Tile.uniform_shell`](../KSRefinement/UniformPerturbation.lean) | Supplies uniform value and derivative row bounds for all five cutoff coefficients at small curvature. |
| Conditional on a regular color-invariant interaction, microscopic data, the plaquette margin, coefficient localization and successful histories | [`uniform_trace`](../KSRefinement/UniformTrace.lean) | Supplies the sharp shell representation and one derivative budget for all allowed grouping lengths. |
| Conditional on a regular color-invariant interaction, microscopic data, full-group curvature gain, coefficient localization and successful histories | [`grouped_trace`](../KSRefinement/GroupedTrace.lean) | Chooses the microscopic tolerance and proves all preliminary margins. |
| Verified on all positive periods | [`KS.Flat.gaussLift_minimum`](../KSRefinement/GaussianMinimum.lean) | Identifies the periodic Gaussian minimizer and its value at every positive incoming ratio on short slabs. |
| Conditional on a regular color-invariant interaction | [`KS.Tile.ShellChart.curvature_gain`](../KSRefinement/NonlinearMargin.lean) | Proves the full-group interior margin required by (7) for every sufficiently large grouping length. |
| Conditional on interaction regularity and positive scale parameters | [`KS.Tile.physical_formula`](../KSRefinement/RootFormula.lean) | Proves the site sum and scale factors in (13) before the local Taylor expansion. |
| Conditional on a regular interaction and an adequate chart | [`KS.Tile.ShellChart.output_locality`](../KSRefinement/BoxComparison.lean) | Compares the six site coefficients on two tori with exponentially small error when their backgrounds agree on a large box. |
| Conditional on a regular color-invariant interaction and an adequate chart | [`KS.Tile.ShellChart.output_gauge`](../KSRefinement/OutputGauge.lean) | Proves invariance at each site under any periodic change of gauge at small curvature. |
| Conditional on a regular color-invariant interaction at a sufficient grouping length, microscopic data, coefficient localization and successful histories | [`localized_trace`](../KSRefinement/LocalizedTrace.lean) | Supplies the preliminary and full-group margins and the uniform derivative estimates. |
| Conditional on the same physical inputs with `ShellChart.Matches` supplying the localization test | [`assigned_trace`](../KSRefinement/AssignedTrace.lean) | Derives the Taylor segments from comparison, gauge symmetry, background derivatives and coefficient matching. |
| Conditional on a regular interaction | [`KS.Tile.ShellChart.periodic_derivatives`](../KSRefinement/PeriodicDerivatives.lean) | Bounds all six stationary coefficients on cubic periods at each finite derivative order. On an adequate chart this also gives the cover Taylor bounds. |
| Conditional on a regular color-invariant interaction, sufficient grouping, microscopic data, normalized tensor limits and successful histories | [`periodic_trace`](../KSRefinement/PeriodicTrace.lean) | Uses the derived background bounds and the stationary correction to reduce coefficient localization to finite-period tensor identities. |
| Conditional on `ResponseConstruction` | [`response_trace_refinement`](../KSRefinement/PhysicalExistence.lean#L89) | Uses absolute conditional response and the same kind of observable comparison. |
