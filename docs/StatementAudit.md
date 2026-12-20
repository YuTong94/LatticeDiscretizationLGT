# Checking the statements of the revised proof

This is a reading guide to the two refinement theorems and the nine named intermediate results in the [paper](../paper/KS_spatial_refinement.pdf). The names below are relative to `KS`. The [index](Correspondence.md) gives the full set of citations for every heading, result and numbered display. The [model audit](ModelAudit.md) follows the operators back to their physical definitions.

The mathematical identifications here come from comparing formulas and quantifiers. Lean checks the cited declarations and their applications in the proofs of (P) and (RT). Some identifications and alternative arguments have proofs outside both dependency chains. The index marks those declarations with †. Neither the index nor the kernel interprets TeX.

## Which results enter the two proofs?

The [citation audit](../paper/Declarations.lean) follows constants occurring in types and proof terms. Of the 1,936 citations, 1,530 occur in the dependencies of `Paper.theorem_P` and 1,663 in those of `RealTime.theorem_real_time`, counting each root itself. The two sets share 1,513 unmarked citations. The index marks the 17 unique to the equal-time proof with **(P)**, the 150 unique to the real-time proof with **(RT)** and the remaining 256 with **†**. A result with a † in the index can establish a physical identification, state an estimate in the paper’s notation or combine several steps already used individually.

| Part of the proof | Used by `Paper.theorem_P` | Separately verified formulation |
| --- | --- | --- |
| Traces and geometry | [`Paper.traces`](../KSRefinement/PaperTrace.lean#L38) and [`Paper.thermal_eq`](../KSRefinement/PaperTrace.lean#L51) | [Matrix Haar probability](../KSRefinement/PaperHaar.lean#L70), [signed origins](../KSRefinement/PaperContour.lean#L49) and [units](../KSRefinement/PaperUnits.lean#L156) |
| Fixed lattice | [Construction of the physical spectrum](../KSRefinement/SpectralExistence.lean#L106) | [Self-adjointness stated explicitly for the closed polynomial operator](../KSRefinement/LatticeOperator.lean#L142) |
| Short slabs | [Identifying the initial interaction](../KSRefinement/TrackAssignment.lean#L50) | [The logarithmic kernel bound with its full prefactor](../KSRefinement/PaperSlab.lean#L55) |
| Laws and exceptional histories | [`Model.grid_tv_regular`](../KSRefinement/PhysicalGrid.lean#L25) and [failure with the common rate of §10](../KSRefinement/PhysicalTrajectory.lean#L62) | [`Paper.regular_comparison`](../KSRefinement/PaperHistory.lean#L97) retains the full power $1/50$ alongside the bound on the conditioned laws |
| Combining the estimates | [Rounding the scales](../KSRefinement/Scales.lean#L95), [the observable bound](../KSRefinement/ReplayObservation.lean#L59) and [the comparison inequality](../KSRefinement/ReplayBalance.lean#L29) | [`PhysicalParameters.comparison_bounds`](../KSRefinement/PhysicalComparisonBounds.lean#L116) states the two estimates at one pair of common levels |

The equal-time proof uses the [periodic gauge](../KSRefinement/GaugePeriodic.lean#L77), [the joint normal event](../KSRefinement/StencilPair.lean#L62) and [the deterministic Wilson estimate](../KSRefinement/WilsonSpatialEstimate.lean#L36). The [real-time audit](../RealTimeAudit.lean) follows the Euclidean comparison, the time increments and the common-sample proof. It also checks the direct scalar proof for arbitrary product length and the independent two-point proof. All cited declarations pass the axiom check and are independent of the optional response argument in the archived draft’s §11.

## Theorem 1.1, equal-time spatial refinement

[Read the theorem](../KSRefinement/PaperStatement.lean#L33) together with the [two diagonal sums](../KSRefinement/PaperTrace.lean#L26). The input is a positive integer $N$, four positive reals with $L/a_0=N$, and a list of rectangles with positive flow times. The list is fixed before refinement. [Signed coordinates](../KSRefinement/PaperContour.lean#L49) give one choice of initial representatives for all levels.

* At **each** level there is a countable orthonormal basis of the physical space. The two sums have common values for every such basis, the numerator is real and the denominator is real and strictly positive. This excludes a vacuous universal quantifier, a divergent sum assigned a default value and division by zero.
* The numerator applies the ordered product of individual multiplication operators and then the Gibbs operator. The half trace is taken once per loop. The two sums in the quotient may use distinct bases, as may the two levels.
* The constants, real limit and threshold precede the choices of $n$, $m\ge n$ and all four bases in the two bounds. The exponent $1/100000000000$ has type real. Both bounds use $\log(L/(a_0/2^n))$ at the coarser level.
* [The joint statement of §10](../KSRefinement/PhysicalComparisonBounds.lean#L116) fixes the two auxiliary grids for each sufficiently fine $n$ **before** quantifying over $m\ge n$. The grouping constraints refer to the auxiliary grids. There is no divisibility condition on $m-n$.

## Theorem 1.2, real-time spatial refinement

[The statement](../KSRefinement/RealTime.lean#L38) takes the same physical parameters and an ordered family of $m$ rectangles. It requires no hypothesis on a Euclidean grid, modulus of continuity or analytic continuation. [The trace expansion](../KSRefinement/RealTime.lean#L24) fixes the sign and order. With $U(t)=e^{-itH_a}$ each factor is $U(-t_j)A_{j,a}U(t_j)$, and the leftmost operator is the Gibbs factor.

* The product runs in index order, even for decreasing, repeated or negative real times. The positive spatial flow times belong to the rectangles. The product may be empty.
* At each level and time tuple, the numerator and denominator sums converge to basis-independent values. The denominator is real and strictly positive. The numerator may be complex.
* One continuous function $v:\mathbb R^m\to\mathbb C$ with $|v|\le1$ is chosen **before** the horizon $H\ge0$. On $[-H,H]^m$ every pair of basis sequences gives uniform convergence to $v$.
* The constants and threshold precede $n'\ge n\ge n_0$ and the four basis choices. [The two suprema](../KSRefinement/RealTime/Result.lean#L64) use the same bound, with $1+\lfloor m/2\rfloor$ successive logarithms of $L/a_n$ and exponent $10^{-11}$. Bounding both suprema is equivalent to bounding the supremum of the maximum in (RT).

[Stationarity and diagonal agreement](../KSRefinement/RealTime/Stationarity.lean) hold both before and after taking the limit. When all real times coincide, Theorem 1.1 gives its single-logarithm estimate at any common time. See [the proof map](RealTime.md#proof-map) for the comparison with the original note.

## Proposition 1.3, fixed lattice

The [graph closure](../KSRefinement/Realization.lean#L120) identifies the polynomial operator with the inverse-resolvent construction. [Positivity of the resolvent](../KSRefinement/Resolvent.lean#L50) is the inequality used for [nonnegativity of the Hamiltonian](../KSRefinement/Realization.lean#L51). [Self-adjointness](../KSRefinement/LatticeOperator.lean#L142) holds on the full space. [Commutation with vertex gauges](../KSRefinement/PhysicalSector.lean#L101) gives invariance of the physical sector, and symmetry gives invariance of its orthogonal complement.

[Existence of the spectral family](../KSRefinement/SpectralExistence.lean#L99), [summability at every positive time](../KSRefinement/SpectralSum.lean#L106) and [strict positivity at every pair of endpoints](../KSRefinement/StrictKernel.lean#L99) concern the full space. The gauge projection and the diagonal identity used for the physical trace are [separate steps](ModelAudit.md#why-the-diagonal-identity-is-legitimate). The fixed-lattice estimates allow constants depending on the lattice.

## Proposition 2.1, short slabs

Set $J=4$ in [`Paper.K1`](../KSRefinement/PaperSlab.lean#L55). Its constants precede the spatial period, the physical parameters and the endpoints. The kernel is evaluated at time $as$, $h=Ga$, and the [prefactor](../KSRefinement/PaperSlab.lean#L20) is $(16\pi^2)^M(2\pi hs)^{-3M/2}$ for $M=2N^2$. The relative cost condition is closed. The algebraic error is of order $M(hs)^5$ before summing slabs.

Two different statements are used for the local densities. [Exponential agreement](../KSRefinement/TrackSlabBox.lean#L81) allows different spatial and temporal counts on the two tori and requires the matching box to fit in both. [The derivative bound](../KSRefinement/TrackSlabJets.lean#L60) uses link logarithms sampled at the centered representatives of a periodic cube. For a fixed order the radius and bound precede its side length and all six coefficients. [The passage to the cover](../KSRefinement/TrackAssignment.lean#L44) uses order fourteen to obtain the thirteen derivatives used in the expansion.

## Propositions 4.1 and 6.1, conditioning and its removal

[`Paper.regular_comparison`](../KSRefinement/PaperHistory.lean#L97) proves these two statements together. Take any sufficiently large initial time count $T$. For any prescribed minimum grouping exponent choose $k$ at least that large and positive. Given $\alpha>0$, choose **one** $\alpha_0\ge\alpha$, the two estimate constants and a lower bound on the terminal level $i$. Only then choose the microscopic levels.

[The event](../KSRefinement/PaperHistory.lean#L19) tests every raw iterate on the schedule, including the input and the output. It uses failure at $q\ge\alpha (N2^\ell)^{-49/50}$ at level $\ell$, with $\alpha_0$ replacing $\alpha$ only on the input of a short first group. Even a zero-step history tests its input. The [chessboard induction](../KSRefinement/Chessboard.lean#L196) controls the cumulative sum through every tested step. The physical bound at any chosen endpoint is $\exp[-q_*(N2^i)^{1/50}]$ for every starting level $n\ge i$.

The bound is strictly below one. Thus the retained event is measurable with positive probability. [The conditional law](../KSRefinement/PaperHistory.lean#L61) first conditions the original Gibbs law and then applies the endpoint map. The comparison takes $n=i+kj$ for a nonnegative integer $j$, and any $m\ge n$. Its spacings are $b=a_0/2^i$ and $a=a_0/2^n$. In [the conversion to physical units](../KSRefinement/PaperHistory.lean#L71), $e^{-2\log(L/b)}=b^2/L^2$ and $e^{4\log(L/b)-(\log(L/a)-\log(L/b))/8}=L^4 b^{-4}(a/b)^{1/8}$. Only fixed factors enter the constant.

## Lemma 7.1, periodic gauge

[`Gauge.small_box`](../KSRefinement/GaugePeriodic.lean#L77) chooses the constant before all three periods, their positive integer lower bound $n$, the nonnegative chord tolerance and the field. The plaquette bound uses a weak inequality. The resulting gauge is periodic on the same box. No condition is placed on the cycle holonomies. [`Gauge.small_gauge`](../KSRefinement/GaugePeriodic.lean#L104) applies this to two equal spatial periods and a possibly different temporal period.

## Proposition 8.1, the common normal event

[`Tile.Route.pair_data_uniform`](../KSRefinement/StencilPair.lean#L62) uses the product of the original normal laws. For fixed grids, stencils and bounds, [`WithFailure`](../KSRefinement/WithFailure.lean#L16) chooses a measurable exceptional set before quantifying over all [controlled reconstructions](../KSRefinement/RouteResidual.lean#L49). The deterministic inputs are the initial bound and step errors of (T3). The transfer to the conditional history is a further argument in §8.

In length units $L=1$, write $z=\log(1/S)$. The level constraint $3z\le\log(1/b)$ is exactly $b\le S^3$. The [amplitude](../KSRefinement/MatchConstants.lean#L24) is $e^{12z/5}=S^{-12/5}$ and [`rare 1 z`](../KSRefinement/Rate.lean#L26) is $\exp(-S^{-1/200})$. The multiplicative constants are independent of the number of steps below $b$.

[`Prepared`](../KSRefinement/SpatialPrepared.lean#L35) includes both parts of (T1). [Linear control](../KSRefinement/HeatUniform.lean#L40) includes the empty difference and both signs of each first difference. The [stencil bound](../KSRefinement/SpatialStencil.lean#L63) applies [`Flow.gain`](../KSRefinement/Flow.lean#L27) to **squared** heat lengths. This turns the powers $-103/100,-82/100,1/5$ into $-2.06,-1.64,2/5$ on the lengths. [`PairData`](../KSRefinement/StencilPair.lean#L18) also checks alignment and (T2) at the single time $b^{1/10}$ with power $149/1000$.

## Proposition 9.1, Wilson comparison

[`SpatialFlow.Local.heat_to_loops`](../KSRefinement/WilsonSpatialEstimate.lean#L36) takes exactly this pair of prepared fields with the Wilson stencils. Its constant precedes both levels, the initial fields and $M$. The implication uses $\delta=b^{1/10}$ and $K=C(1+M)$ with $\delta K^{12001}\le 1$. Its conclusion is $\exp(K^{1000000})\delta^{17/100}$ for the difference of the two flowed insertions. [The unit conversion](../KSRefinement/PaperUnits.lean#L141) preserves the whole insertion with observation times divided by $L^2$. [The dependency audit](../Audit.lean) checks that this comparison occurs in the proof of the physical theorem.

## Proposition 11.1, Euclidean increments

[The increment estimate](../KSRefinement/RealTime/Increment.lean#L52) concerns a mean absolute difference under a single physical spacetime law. For any sufficiently large initial time count, the constants work for every level, every loop in the fixed finite family and every starting slice. The separation $u$ must be positive, sufficiently small and an integer multiple of that lattice’s Euclidean step. The estimate is $2\exp(-c[\log(\beta/u)]^\kappa)$ with $\kappa=10^{-11}$.

[The offset comparison](../KSRefinement/RealTime/TimePair.lean) and [the transfer to the physical law](../KSRefinement/RealTime/OffsetCost.lean) compare both slices with one coarse field at time zero. The comparison cell depends on $u$. [The common grid for expectations](../KSRefinement/RealTime/CommonGrid.lean) is chosen separately, before the finer cutoff.

## Lemma 12.1, common Euclidean samples

In [the sampling statement](../KSRefinement/RealTime/EndpointSamples.lean#L85), $N$ counts nodes. For large $N$ with $N\Delta\le\min(D/6,1)$, the nodes are fixed in the middle third of $[0,D]$. For each signed gap $|t|\le2H$ the coefficients are chosen before the system and the end vector. Their absolute sum is at most $e^{41N}$. The same formula on both lattices is what allows the [two-end comparison](../KSRefinement/RealTime/PairSamples.lean) to use the scalar Euclidean estimates.

[The total error](../KSRefinement/RealTime/SampleError.lean#L68) charges each approximation only for the coefficient sums of earlier steps. [The degree choice](../KSRefinement/RealTime/SampleDegrees.lean) works backwards. Pairing the ends takes $\lfloor m/2\rfloor$ steps, including the final split for even $m$.
