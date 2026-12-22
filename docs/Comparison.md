# From thermal traces to the spatial refinement bound

The [physical theorem](../KSRefinement/PhysicalTraceBounds.lean) gives the equal-time pair and limit bounds in §1.3. For the ordered real-time bounds, see [§§11–12](RealTime.md). The [status guide](Status.md) identifies the hypotheses of the intermediate reductions. The names below are relative to the Lean namespace `KS`.

## From the Hamiltonian to the Euclidean law

[`Hamiltonian.lean`](../KSRefinement/Hamiltonian.lean) defines the left link derivatives, their second derivatives and the pointwise Hamiltonian
$H=(G/2)\sum_e C_e+4W/(Ga^2)$.
The proof checks the bare coupling substitution and the spin-$1/2$ eigenvalue $3/4$ on every real-linear coordinate of one link. The plaquette energy $W$ also generates the Wilson flow.

[`Wilson.lean`](../KSRefinement/Wilson.lean) represents $SU(2)$ by unit quaternions, relates the real part to the normalized trace and proves gauge covariance along paths. [`Energy.lean`](../KSRefinement/Energy.lean) proves dissipation in the Casimir metric. [`WilsonODE.lean`](../KSRefinement/WilsonODE.lean) proves global existence, preservation of the link constraints, uniqueness and continuity in the initial configuration. [`FlowGauge.lean`](../KSRefinement/FlowGauge.lean) proves equivariance by differentiating gauge invariance of the energy and applying uniqueness. These proofs construct the flow used in `Model.insertion`.

At each mesh, [`Physical.lean`](../KSRefinement/Physical.lean) specifies the two analytic inputs to `Model`.

* `Hamiltonian.Spectrum` supplies a Hilbert basis of the entire gauge-invariant subspace of spatial $L^2$, with continuous representatives in the differential domain solving $H\psi_i=E_i\psi_i$.
* `Hamiltonian.Heat` supplies continuous, strictly positive, symmetric, simultaneously gauge-invariant kernels for $t>0$. It requires the generator identity $\partial_t K_t f=-K_t(Hf)$ on the stated test functions, with the identity at zero and a right derivative there.

Lean constructs both objects. [The finite-lattice proof guide](FiniteLattice.md) describes the main steps. In particular, [`Identification.lean`](../KSRefinement/Identification.lean) identifies every eigenbasis allowed by `Spectrum` with a diagonalization of the physical self-adjoint operator. It proves uniqueness of the positive-time kernels, the exact slab laws and the normalized trace at fixed physical parameters. The construction permits constants depending on the lattice size and spacing.

The proof of the trace identity starts from the spectral series for the Gibbs operator.

1. `Heat.action` solves the scalar evolution on the eigenfunctions. [`KernelCycle.lean`](../KSRefinement/KernelCycle.lean) contracts the cyclic Haar integral, and [`Transfer.lean`](../KSRefinement/Transfer.lean) computes the action of the projected powers.
2. [`HeatComposition.lean`](../KSRefinement/HeatComposition.lean) proves equality of the continuous projected kernel rows from their basis coefficients. In particular, the power at time step $\beta/k$ with $k$ factors equals the square at half time, including on the diagonal, for every integer $k>0$.
3. [`Parseval.lean`](../KSRefinement/Parseval.lean) and [`Thermal.lean`](../KSRefinement/Thermal.lean) give the spectral expansion and normalization. `Model.partition` proves summability and strict positivity of the partition sum. `Model.euclidean` identifies the correlation with the exact slab expectation. `Model.subdivision` proves equality of the time-zero probability measures for all positive initial counts $T,T'$, with $T2^n,T'2^n$ slices at level $n$. The spectral correlation itself is independent of this auxiliary choice.
4. [`GibbsTrace.lean`](../KSRefinement/GibbsTrace.lean) constructs the Gibbs operator as a norm-convergent sum of weighted rank-one projections. `Gibbs.HasTrace A z` means the diagonal of $A$ sums to $z$ in every Hilbert basis indexed by the natural numbers. `Gibbs.trace_mul` proves this for the product of the Gibbs operator with any bounded linear operator, by bounding the double series using Parseval before interchanging sums.
5. [`PhysicalTrace.lean`](../KSRefinement/PhysicalTrace.lean) constructs the bounded multiplication operator on the gauge-invariant subspace. `Model.gibbs_eigen`, `Model.gibbs_trace_pos` and `Model.insertion_trace` verify the spectral action, positivity of the denominator and the numerator formula. These yield the basis-independent trace ratio used above.

The earlier conditional entry points `assembled_P`, `parseval_P`, `spectral_P` and `KS.theorem_P` remain available. The result from physical parameters is named `KS.PhysicalParameters.theorem_P`. [`transfer_P`](../KSRefinement/Dyadic.lean) provides a separate proof from one-step spectral data. It uses the midpoint on all levels $n\ge1$, so the initial time count may be odd.

## Two comparisons through a common lattice

**The two comparisons use the same maps to the common lattice.** On the coefficient route, `PairData` in [`Convergence.lean`](../KSRefinement/Convergence.lean) stores measurable maps from levels $n,m$ to level $i$. Their pushforwards appear in `CoarseData`. Their compositions with the level-$i$ observable appear in the two `ObservableData` terms. [`Comparison.lean`](../KSRefinement/Comparison.lean) proves (A) by Hahn decomposition with total variation defined as the supremum over measurable events. This explains the factor two.

**The coefficient route compares laws by iteration and normalization.** [`Iteration.lean`](../KSRefinement/Iteration.lean) proves the triangular induction for the degrees $k\ge2$, $2\ell+k\le12$, at the rate exponent $1/8$. [`Transport.lean`](../KSRefinement/Transport.lean) propagates multiplicative errors through positive fiber integrals, tracks field-independent constants and bounds the normalized densities. [`Chessboard.lean`](../KSRefinement/Chessboard.lean) proves a uniform tail bound from a mixed-scale recurrence. [`Coarse.lean`](../KSRefinement/Coarse.lean) combines these estimates and removes the restrictions to the regular events.

**The estimate on the observables requires a successful reconstruction.** [`Observe.lean`](../KSRefinement/Observe.lean) deduces domination of a conditional history law by its trial law from the factorization and one-step errors. The proofs in [`HistoryTail.lean`](../KSRefinement/HistoryTail.lean) and [`Reconstructed.lean`](../KSRefinement/Reconstructed.lean) derive the exceptional probability and observable comparison from a trial coupling, conditional stopping estimates, the initial mismatch and bounds along flow intervals. [`Cutoffs.lean`](../KSRefinement/Cutoffs.lean) verifies the time-window condition for $\delta=b^{1/10}$, where lengths in this calculation are in units of the period. [`Stability.lean`](../KSRefinement/Stability.lean) substitutes the bound on the random size parameter into the deterministic error estimate. The proof uses the exceptional probability and the absolute bound two on the complement to obtain (L2).

**The final scale choice includes integer rounding.** [`Scales.lean`](../KSRefinement/Scales.lean) chooses two levels on a common grouped dyadic hierarchy. For $x=\log(L/a_n)$, $y=\log(L/b)$ and $z=\log(L/S)$, the ranges used in the calculation are

$$
\frac{x}{64}\le y\le\frac{x}{48}, \qquad
\frac{\log x}{10^8}\le z\le\frac{2\log x}{10^8}.
$$

The lower bound on $z$ makes the exceptional probability small enough. The upper bound gives $\exp(10^7 z)\le x^{1/5}$, so the positive stability exponent is dominated by the negative term $0.017y$. [`Rate.lean`](../KSRefinement/Rate.lean) and [`Limit.lean`](../KSRefinement/Limit.lean) carry out the comparison and pass to the limit by completeness of the real numbers.

## Applying the estimates to the physical model

For every fixed physical input, [PhysicalTrajectory](../KSRefinement/PhysicalTrajectory.lean) chooses a short aspect and a sufficiently long grouping to obtain the multiscale law comparison. [The physical replay](Slice.md#conditional-draws-along-the-physical-replay) supplies the Gaussian draws, and [the spatial estimates](Slice.md#reduction-to-the-deterministic-wilson-comparison) give simultaneous control of the linear heat fields, quadratic terms and mismatch. These use the same intermediate levels as the law comparison.

[The Wilson estimate](WilsonFlow.md#completing-the-deterministic-estimate) applies to the selected spatial fields. [PhysicalSpatialRefinement](../KSRefinement/PhysicalSpatialRefinement.lean) combines it with the two-grid criterion. [PhysicalTraceBounds](../KSRefinement/PhysicalTraceBounds.lean) identifies the two-sided quantitative statement and the limit for the complex normalized trace. No choice of auxiliary Euclidean time subdivision, comparison law or spatial estimate is required from the caller.

### Reflection with bounded functions

The actual input from the physical law is [a limit of finite Gram matrices](../KSRefinement/KSReflection.lean) on half-space events. [Complex linear combinations](../KSRefinement/HalfSpaceGram.lean) give a nonnegative quadratic form without assuming invertibility. [Approximating an observable in its range](../KSRefinement/HalfSpaceObservable.lean) keeps every fiber measurable with respect to the same closed half. The limit gives a real nonnegative reflected integral. Testing two functions with a relative factor of $i$ gives symmetry. The [quadratic discriminant](../KSRefinement/HalfSpaceSchwarz.lean) then gives Cauchy–Schwarz, also for null vectors.

[The board estimate](../KSRefinement/HalfSpaceBoard.lean) applies to finite families of nonnegative bounded measurable labels whose copies have the prescribed support and orientations. The [rectangular form](../KSRefinement/RectangularBoard.lean) allows $2p_0,2p_1,2p_2$ tiles for arbitrary positive integers $p_i$. The [disagreement count](../KSRefinement/BoardLabels.lean) sums the indicators of each color across edges. Copying either half removes disagreements at the cuts. [The physical tests](../KSRefinement/SingleBoard.lean) and the [exceptional copies](../KSRefinement/ExceptionalCell.lean) use the underlying event formulation and verify their geometric hypotheses on the periodic grid.

### Uniform first failure through every tested level

[The event in §6](../KSRefinement/PaperHistory.lean) is a union over a finite set of tested dyadic levels, including the initial and terminal fields. It tests the plaquettes of the iterates of the raw map on the periodic lift. A plaquette at equality fails. In terms of the spatial side count $z$, the test threshold is $c z^{-49/50}$ in Wilson cost. The larger coefficient $b$ applies only at the input of a short first group. Here $c,b$ denote cutoff coefficients, unrelated to the slab aspect or spacings. [The identity with the complement of the retained set](../KSRefinement/PaperHistory.lean) uses the lift of the actual endpoint and the equality of the two threshold formulas. Even a route with zero steps tests the input field, with the standard coefficient.

For each physical system, all sufficiently large initial time counts $T$ and any prescribed lower bound on the grouping exponent, `Paper.R4` supplies a group size. For every $c>0$ it then gives $b\ge c$ and $q>0$ such that, for all sufficiently large terminal indices $i$ and **every** microscopic index $n\ge i$, the failure probability is at most

$$
  \exp\big[-q(N2^i)^{1/50}\big].
$$

[The proof](../KSRefinement/SharpHistory.lean) invokes the full induction on the unconditioned measure after deriving the restricted moments on the actual trajectory. It absorbs the polynomial count into the exponential. The slower common error function used to combine several estimates downstream is sufficient for (P).

[The joint statement](../KSRefinement/PaperHistory.lean#L97) also gives the total variation bound for the two conditional laws using the same $T$, grouping and cutoff coefficients. The conditioning sets have positive mass by the strict inequality between the failure bound and one. The [statement guide](StatementAudit.md) gives the conversion between logarithmic levels and physical lengths.

### Both errors at one pair of levels

[`PhysicalParameters.comparison_bounds`](../KSRefinement/PhysicalComparisonBounds.lean) proves the estimates in §10 for the exact Gibbs law. For every sufficiently large initial time count $T$ one can choose the grouping length at least as large as prescribed. Then there are constants $B>0$, $A\ge 2$, $q>0$ and fixed scale thresholds. For every sufficiently large $n$ there is a pair of grouped levels $j\le i\le n$ that works for every $m\ge n$. Write $x=\log(L/a_n)$, $y=\log(L/a_i)$, $z=\log(L/a_j)$ and $H=A(1+A)^{10^6}+1$.

$$
\begin{aligned}
 d_{\rm TV}(\mu_{n,i},\mu_{m,i}) &\le B e^{-x/32},\\
 \mathbb E_m |F_m-F_i\circ B_i|
 &\le (A+3)\exp(H e^{10^7 z}-17y/1000)
   + 2(1+A^2)\exp(-q e^{z/200}).
\end{aligned}
$$

Here $B_i$ is [the endpoint map](../KSRefinement/BinaryGrid.lean) used to define [the blocked measures](../KSRefinement/PhysicalGrid.lean) and [the observable discrepancy](../KSRefinement/ReplayObservation.lean). The expectation is under the full law at level $m$. Setting $m=n$ gives the other expectation in (A). [`Trajectory.observable_cost`](../KSRefinement/PhysicalComparisonBounds.lean) also states the observable bound before rounding, for any common and terminal levels satisfying the scale conditions and the time window. This permits a new choice of terminal grid while keeping the same common level $i$.

The exceptional set can be stated directly in terms of the observable. In [the same file](../KSRefinement/PhysicalComparisonBounds.lean), `Trajectory.observable_tail` takes
$$
 D_*=(A+3)\exp(H e^{10^7z}-17y/1000),\qquad p_z=\exp(-q e^{z/200}).
$$
The event $|F_m-F_i\circ B_i|>D_*$ is measurable. Its probability is at most $A p_z$ under the trial replay and $(1+A^2)p_z$ under the unrestricted physical law. The same constants give the bound on the mean. The proof transfers an inequality for the scalar error along the conditional kernels and bounds the likelihood ratio on the exceptional event. It requires no simultaneous measurable choice of gauges for all pasts.

### A sharper logarithmic exponent

The manuscript takes $z$ of order $10^{-8}\log x$. The pre-rounding estimate in [PhysicalComparisonBounds](../KSRefinement/PhysicalComparisonBounds.lean) also permits the following choice. Set $H=A(1+A)^{10^6}+1$ as above and let $d=k\log 2$, the spacing between successive grouped levels. [TerminalScale](../KSRefinement/TerminalScale.lean) rounds on the hierarchy through $i$ to obtain

$$
 \frac{\log x-\log(10^4 H)}{10^7} - d
 \le z\le \frac{\log x-\log(10^4 H)}{10^7}.
$$

The time window still holds for large $x$ because $y\ge x/64$ and $0\le z\le\log x$. Now $H e^{10^7 z}\le x/10^4$ while $17y/1000\ge17x/64000$. Consequently the first term in the observable estimate is exponentially small in $x$. For the second term,

$$
 q e^{z/200} \ge q \exp\!\left(-\frac{d+\log(10^4 H)/10^7}{200}\right)
             x^{1/2000000000}.
$$

The coefficient of this power of $x$ is positive and independent of both cutoffs. [PhysicalSharperRate](../KSRefinement/PhysicalSharperRate.lean) proves both estimates with $\kappa=5\cdot10^{-10}$ and the same limit. This improves the exponent by a factor of 50. The constants and threshold can change. There is no claim of optimality or of a power law in the mesh.

### Real times on a common grid

The level in (L0) also gives a common Euclidean time step $\Delta=c_0 b$. The law comparison (L1) covers all the spacetime links. For (L2) apply the estimate to each loop separately. [Translation by one common cell](../KSRefinement/RealTime/Translation.lean) commutes with blocking, so each factor can be evaluated at any retained slice. [Telescoping](../KSRefinement/RealTime/CommonGrid.lean#L58) then costs the sum of the individual errors and one total variation comparison for the product. The bound holds uniformly over the selected times.

The additional [increment estimate](RealTime.md#time-regularity) is on a single lattice. Its comparison scale depends on the Euclidean displacement. Together these inputs allow [continuation to ordered real times](../paper/sections/12-real-time.tex). The comparison to every finer mesh passes [directly to the limit](../KSRefinement/RealTime/Limit.lean). The general real-time rate uses one extra logarithm for each pair of insertions. The summability argument above concerns (P).

### The response argument in archived §11

This earlier conditional alternative is outside the scope of the main proof. [Audit.lean](../Audit.lean) and [RealTimeAudit.lean](../RealTimeAudit.lean) check that both physical theorems are independent of it.

[`Tilt.lean`](../KSRefinement/Tilt.lean) proves the convexity and derivative bounds for bounded exponential tilts. [`RoundedResponse.lean`](../KSRefinement/RoundedResponse.lean) handles rounding to a grouped dyadic mesh. [`ResponseTV.lean`](../KSRefinement/ResponseTV.lean) passes from a bound on the absolute logarithmic response to the distance between endpoint laws, using a countable dense set of interpolation parameters and continuity to obtain one common full-measure set.

Under the interpolation hypotheses with $C\ge0$, $0<a\le1/2$, $a^{1/64}/s\le b\le a^{1/64}$ and $s=2^k$, [`Response.Interpolation.tv`](../KSRefinement/Interpolation.lean) proves
$$
 d_{\rm TV}(\nu_0,\nu_1)\le 7 C s^5 a^{31/512}.
$$
[`ResponsePair.atScales`](../KSRefinement/ResponseConvergence.lean) applies this estimate to the conditional pushforwards, removes the restrictions to the regular events and uses the same two reconstruction maps to compare observables. Both routes then apply `convergence_of_comparison`.
