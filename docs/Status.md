# Proof status and remaining assumptions

**The manuscript proposes (P). This formalization proves (P) under explicit hypotheses.** All names below are relative to `KS`. The manuscript and the separately checked formal statements serve different purposes. The statement of each Lean theorem determines exactly which hypotheses it uses.

## What follows from the physical data

Start with [`PhysicalParameters`](../KSRefinement/PhysicalExistence.lean). The parameters are positive $G,L,\beta,a_0$ and a positive integer $N=L/a_0$. The formal observables use a finite list of [rectangles](../KSRefinement/Wilson.lean) on the initial grid. The time subdivision starts with any positive integer $T$.

* `PhysicalParameters.model` constructs the interacting model at each mesh. The physical spectrum, regular eigenvectors and heat kernels are **proved to exist**. The [finite-lattice guide](FiniteLattice.md) describes the operator domains and heat equation.
* [`WilsonODE.lean`](../KSRefinement/WilsonODE.lean) and [`FlowGauge.lean`](../KSRefinement/FlowGauge.lean) prove existence, uniqueness, continuous dependence and gauge equivariance for the lattice flow.
* `PhysicalParameters.exact_trace` proves positivity of the trace denominator and the exact integral formula in any countable physical Hilbert basis. `PhysicalParameters.subdivision` proves independence of the time-zero marginal from $T$. The bounds used to construct the heat kernel may depend on the lattice.
* [`Model.reflection_positive`](../KSRefinement/KSReflection.lean#L49) proves reflection positivity of the exact measure at levels $n\ge 2$. [`Model.R3`](../KSRefinement/ExactBoard.lean#L18) derives the mixed chessboard inequality for the specified layouts. [`Model.microscopic`](../KSRefinement/InitialMoment.lean) gives a microscopic exponential moment estimate with the volume dependence explicit and constants independent of the refinement level. [`Model.bounded_history`](../KSRefinement/InitialHistory.lean) treats histories of bounded depth.

## What the trace convergence theorems take as input

The last arguments of the two [general trace refinement theorems](../KSRefinement/PhysicalExistence.lean#L84-L93) are the main open obligations. The physical construction above does not supply these arguments.

| Route | Required witness | What the witness supplies |
| --- | --- | --- |
| Coefficient comparison | [`Construction`](../KSRefinement/Assembly.lean#L50) | Shared scale parameters, a coefficient system with a comparison proof and, eventually for every finer pair and every allowed pair of grouped intermediate scales, a `CoupledPair`. Its maps must serve both the law comparison and the observable comparison. |
| Conditional response | [`ResponseConstruction`](../KSRefinement/ResponseConvergence.lean#L77) | Common scale parameters and `ResponsePair` witnesses for the selected comparisons. These include an interpolation of the actual conditioned pushforwards with bounds on the response and estimates for the reconstructed observables. |

The [`Reconstructed`](../KSRefinement/Reconstructed.lean#L52) fields include a trial law, comparison with the backward law, a coupling and a stopping argument, a bound on the exceptional set, initial mismatch and estimates along the flow. The proof then bounds the discrepancy of the Wilson observables. The [comparison guide](Comparison.md) explains the common-grid argument, rounding and passage to the limit.

[`PhysicalParameters.diagram_trace`](../KSRefinement/TrialTrace.lean) gives a more specialized coefficient route. It uses a short slab aspect ratio, an admissible spatial decay rate, explicit size conditions, a [`Block.System`](../KSRefinement/SourceAssembly.lean) and the `Histories` hypothesis for the resulting interaction. In particular [`Trial.History`](../KSRefinement/TrialPair.lean) still asks for the normalized densities, shell comparisons and two reconstructions. A formula for a proposed action alone cannot fill these fields.

## Which estimates are available

| Draft | Verified scope | Remaining application to the interacting model |
| --- | --- | --- |
| §2 | The [microscopic comparison](../KSRefinement/Microscopic.lean) and [bridge estimates](../KSRefinement/Slab.lean) give error bounds under their stated kernel and locality assumptions. The exact heat kernel exists at every positive time. | Derive the uniform short-slab approximation on the regular domain, including the required path, transport and exit estimates. |
| §3 and §§4.1–4.3 | The [averaged Gaussian calculation](Gaussian.md) proves the Fourier estimates, composition and cutoff comparison. The [binary map](../KSRefinement/BinaryBlock.lean), [gauge identities](../KSRefinement/BinaryGauge.lean) and [locality](../KSRefinement/BinaryLocal.lean) are explicit. [The logarithmic derivative and quadratic error](Gaussian.md#differential-of-the-su2-block-map) identify the centered linearization with the Gaussian operator. [Tree coordinates](Gaussian.md#tree-coordinates-for-the-hard-constraint) and a uniform box for the hard equation are proved on the cover and on the periodic support. [Haar integration over the trees](Gaussian.md#periodic-fields-and-the-haar-integral) is exact for the physical law and gives a tree average for general trial weights. [The scalar flat rule](Gaussian.md#a-finite-right-inverse-at-identity) has a finite right inverse and a curl filling on its kernel. The exact derivatives at identity satisfy [uniform periodic matrix bounds](Uniformity.md#uniform-gaps-for-the-actual-periodic-flat-rule). [The classical Hessian at identity](Uniformity.md#connection-to-the-classical-energy) equals the Gaussian matrix and has the projected gap at all ratios. [Fréchet derivative bounds](Uniformity.md#differentiation-of-the-infinite-density) for the scaled trial polynomial hold to every finite order. [The transported lift](Uniformity.md#small-curvature-and-the-linearized-constraint) gives an arbitrarily accurate right inverse on the cover and a [uniform periodic Gram gap](Uniformity.md#gram-gap-on-the-small-curvature-box) at small curvature. The [orthogonal right inverse and both projections](Uniformity.md#orthogonal-right-inverse-for-the-hard-equation) have uniform exponential rows. [Equation (5)](Uniformity.md#the-nonlinear-constraint) has a unique small solution for each prescribed kernel coordinate, with convergence of the iteration and a uniform size bound. [The smooth inverse](Uniformity.md#the-smooth-inverse-and-determinants) and [fixed-background coarea identity](Uniformity.md#coarea-in-logarithmic-coordinates) give both determinants in (6) and the auxiliary Gaussian for Lebesgue integration in the box. [The normalized Haar density](Uniformity.md#the-haar-factor) is smooth and positive in translated exponential link coordinates. [The moving-center theorem](Uniformity.md#evaluation-at-a-moving-center) gives a continuous output density for a continuous weight supported in the chart. [The grouped free-link theorem](Uniformity.md#the-regular-plaquette-cutoffs) treats the sharp plaquette cutoffs. The critical-point and Morse estimates still have hypotheses on the interactions and energy Hessians. | Relate the nonlinear constrained integration to the averaged linear problem. Connect the free-link identity to the trial law and prove the higher derivative and localization estimates on actual backgrounds. |
| §4.4 | [The shell calculation](#conditional-gaussian-integration) proves (9)–(11) for the specified tilt of a product Gaussian law, with a volume-linear order-five remainder for the extended polynomial perturbation. | Verify the change of variables and box inclusions for the KS law, and the global derivative bounds for the cutoff perturbation. |
| §§4.5–4.8 | [Rooted assignments](../KSRefinement/RootAssignment.lean), [diagonal products](../KSRefinement/DiagonalProduct.lean) and [source assembly](../KSRefinement/SourceAssembly.lean) handle the coefficient comparison for the given inputs. | Construct the microscopic seeds and nonlinear sources, verify their one-step identities and prove the local segment and derivative estimates for the interacting energies. |
| §§5–6 | [Gaussian coercivity](../KSRefinement/QuadraticCoercivity.lean), [trial coercivity](../KSRefinement/TrialCoercivity.lean) and [trial moments](../KSRefinement/TrialPartition.lean) apply on the stated regular regions. [`Model.uniform_history`](../KSRefinement/UniformHistory.lean#L59) proves an arbitrary-depth failure estimate under the matching assumption. | Show that the regular pushforwards match the trial weights with the required errors at the earlier levels. |
| §§7–9 | A [local gauge extension](../KSRefinement/Gauge.lean) is proved under the stated chart hypotheses. The [backward kernels](../KSRefinement/BackwardKernel.lean) and [replayed laws](../KSRefinement/PhysicalReplay.lean) are constructed. [History tails](../KSRefinement/HistoryTail.lean) and [observable transfer](../KSRefinement/ReplayObservation.lean) quantify how trial-law estimates transfer. | Complete the global small gauge, the slice fluctuation and covariance bounds including the quadratic brackets, and the uniform deterministic comparison of the nonlinear Wilson flows on successful histories. |
| §10 | [Scale selection](../KSRefinement/Scales.lean), [convergence](../KSRefinement/Convergence.lean) and [summability](../KSRefinement/Dyadic.lean) are proved from the comparison hypotheses. | Supply the witnesses above at the required scales with constants independent of refinement depth. |
| §11 | [Interpolation](../KSRefinement/Interpolation.lean) and [response TV](../KSRefinement/ResponseTV.lean) bound the endpoint distance from an absolute response estimate. | Construct the interpolations for the actual conditional laws and prove their slope, trial-action and remainder bounds. The observable comparison is also required. |

### Conditional Gaussian integration

For a bounded measurable perturbation, [`Shell.thermodynamic`](../KSRefinement/ShellTilt.lean) proves (10). For positive variance, a bounded differentiable perturbation and differentiable tests with the required integrable products, [`Shell.ibp`](../KSRefinement/ShellParts.lean) proves (11). For jointly measurable, bounded perturbations with a uniform coordinate derivative bound $D$, positive variance $t$ and tilt parameter in $[0,1]$, [`Shell.coupled_family`](../KSRefinement/ShellCoupling.lean) constructs a jointly measurable draw of the tilted law and proves $|w_i-\sqrt{t}Z_i|\le Dt$ for every coordinate. [Clipping](../KSRefinement/ShellTail.lean) and [mixed moments](../KSRefinement/TiltedMoments.lean) include the dependence on the variance and the coordinate count.

[`Shell.Wick.tilted_recursion`](../KSRefinement/TiltedWick.lean) proves the contraction identity including the derivative of the perturbation. [`Shell.Pure.insertion`](../KSRefinement/RadialSeries.lean#L54) transfers an order-$k$ expansion of pure coordinate moments to an insertion with $2k$ bounded [derivative rows](../KSRefinement/DerivativeRows.lean). The [moment induction](../KSRefinement/ShellRecursion.lean) now proves the required premise for polynomial perturbations. Each contraction contributes a factor of the variance, so the order-$k+1$ calculation uses only order-$k$ insertions. The [pure moment constants](../KSRefinement/PureExpansion.lean) depend on the word length, the order and the uniform derivative bounds, independently of the number of coordinates.

For $V_t(x)=\sum_{j=0}^4 t^j v_j(x)$, let $J$ index the scalar coordinates and $X$ have independent centered Gaussian coordinates of variance $t$. The [perturbation hypotheses](../KSRefinement/ShellPolynomial.lean) are differentiability of each $v_j$, a bound $|v_j|\le |J|D$ and the bound $D$ for nine further derivative rows of each fixed first partial derivative. The bounds must hold globally after extension. Then [`Shell.fifth_order`](../KSRefinement/ShellFreeEnergy.lean) gives coefficients $a_0,\ldots,a_4$ independent of $t$ and a constant $A$ depending only on $D$ such that for $0<t\le1$,

$$
\left|-\log\mathbb E \exp(-V_t(X))-\sum_{j=0}^{4}a_jt^j\right|
\le A |J|t^5,\qquad |a_j|\le A |J|.
$$

The proof integrates the coefficients in the tilt parameter. It does not establish that the KS change of variables produces functions satisfying these hypotheses.

### Restricting the extended integral

[`Shell.Overlap`](../KSRefinement/ShellDomain.lean) states a change-of-variables identity on the shared region, for every measurable event of the original shell. Its left side includes the retained auxiliary Gaussian mass. Its right side integrates the unnormalized tilted Gaussian on the image. The image must contain the product box of radius $c t^{49/100}$, and the auxiliary region must contain a box of fixed radius $c>0$.

[`Shell.normal_survival`](../KSRefinement/ShellBoxes.lean) bounds the logarithm of the retained mass using the independent normal inputs. This gives a linear dependence on the number of coordinates even if the union bound on the discarded mass exceeds one. [`Shell.regular_fifth_order`](../KSRefinement/RegularShell.lean) proves the fifth-order estimate for the original integral under these hypotheses. The same coefficients work for every such restriction. The smallness threshold depends only on $c,D$ and the error is at most $A\max(|J|,|K|)t^5$, where $K$ indexes the auxiliary variables.

[`Shell.regular_draw`](../KSRefinement/RegularDraw.lean) also constructs a jointly measurable coupling on backgrounds with a measurable inverse chart and measurable image membership. It has the exact normalized original marginal. Inside the smaller normal box the sample is the decoded tilted draw. Outside the accepted region an [independent sample](../KSRefinement/ShellDecoding.lean) corrects the law. The result still needs the geometric overlap and the identification of the resulting measure with each KS backward kernel.

### From Taylor coefficients to the microscopic comparison

The [slab parametrix](../KSRefinement/SlabParametrix.lean) uses the Haar prefactor in §2, the classical action and the four positive powers of the coupling after the constant transport term. Its logarithm on the entire time circle has the signs of the negative log action in (2).

For a single root and loop order $\ell$, [`Trial.Segment`](../KSRefinement/RootTaylor.lean) requires a localized ray, the value and Taylor coefficients at zero, and a derivative bound of order $13-2\ell$ on the unit interval. The localization rate and the tensor decay rate may differ. Both rates times the cutoff radius must exceed or equal $6|\log t|$.

* [`Trial.first_omission`](../KSRefinement/OmittedPower.lean) proves (4), allowing the factor $(1+|\log t|)^2$ for each occurrence of the displacement $t^{49/100}$.
* [`Axial.restore`](../KSRefinement/AxialCut.lean) bounds the omitted tuples of the actual infinite array by its weighted norm times the exponential tail and the coordinate bound to the tensor degree. [`Trial.uniform_jet`](../KSRefinement/LoopDegree.lean) gets the required bound at every ratio from a regular interaction.
* [`Trial.Localized.action_error`](../KSRefinement/LocalAction.lean) applies Taylor's theorem, restores the tails, sums all six orders and counts all periodic vertices. For $t=GL/(N2^i)$ the total error is bounded by a constant times $(N2^i)^{-2}$.
* [`Tile.SeedData.initial`](../KSRefinement/InitialAction.lean) combines the estimate with the two survival profiles of §2 and the [exact normalization](../KSRefinement/RegularDensity.lean) of the physical slab law. The scalar from the value at the flat field disappears in the measure comparison.

The construction of the transport solutions and their survival profiles, and the localization, differentiation and identification of the physical Taylor coefficients, remain open.

### The grouped integral and the physical trace

The [intrinsic shell coefficients](../KSRefinement/ShellCoefficients.lean) are the unique coefficients through order four in the expansion as the variance tends to zero from above. The [restricted estimate](../KSRefinement/RegularShell.lean) holds with these same coefficients, regardless of the particular derivative bound or overlap. For incoming variance $t$ and outgoing coupling $u$, [rescaling](../KSRefinement/ShellIntegral.lean) multiplies the constrained minimum by $u/t$ and the coefficient of $t^j$ by $(t/u)^j$.

[`Tile.StepData`](../KSRefinement/StepIntegral.lean) requires a measurable factorization of the exact unnormalized pushforward over coarse product Haar measure. The factors are the exponential of the classical minimum with a field-independent scalar, and a restricted shell integral represented by a change of variables. The coordinate counts must be bounded by a constant times the fine volume. The data also include the local Taylor segments for the resulting coefficients on the coarse grid.

[`Tile.StepData.integrate`](../KSRefinement/StepIntegral.lean) proves the comparison, including integrability. [`Tile.Charts.rules`](../KSRefinement/ChartRules.lean) obtains all three single-step tests and a common starting grid from the microscopic and grouped data with uniform constants. The coarse-grid remainder costs at most $2^{2k}$ times the incoming squared mesh for groups of at most $k$ dyadic steps.

[`PhysicalParameters.chart_trace`](../KSRefinement/ChartTrace.lean) proves quantitative convergence given these charts for a regular interaction, the successful-history estimate below, and the indicated scalar inequalities. This theorem fixes the physical coupling to $GL$. It also applies when regularity is proved directly, without a diagram representation. The chart and successful-history hypotheses remain substantial open problems for the physical model.

### The single-step criterion for the physical trace

[`Tile.Rules`](../KSRefinement/SingleStep.lean#L33) isolates three comparisons of measures. The first compares the microscopic law on each of two regular domains with a trial density. The second covers a shorter initial group. The third covers every full group and incoming ratio. They are explicit mathematical assumptions.

For a specified diagram system satisfying those rules and the scalar parameter conditions, [`Model.grid_power`](../KSRefinement/PhysicalGrid.lean#L72) bounds the total variation of the actual blocked measures on a selected common grid. [`Model.Success.observation`](../KSRefinement/ReplayObservation.lean) makes the additional successful-history hypothesis explicit for the observable. [`Model.compare_blocked`](../KSRefinement/ReplayBalance.lean) compares each observable with its image under the same endpoint map used for the law.

[`PhysicalParameters.replay_trace`](../KSRefinement/ReplayLimit.lean) combines these results into the full quantitative conclusion under the following hypotheses.

* A [`Block.System`](../KSRefinement/SourceAssembly.lean) supplies the common interaction, including the preliminary seeds and connected formulas for the sources.
* `Tile.Rules` holds for the three single-step comparisons above, with a fixed starting level. This implies the likelihood and tail estimates for all depths.
* [`Model.Success`](../KSRefinement/ReplayObservation.lean) holds on the specific [replayed law](../KSRefinement/PhysicalReplay.lean) constructed from this interaction. It requires a rare exceptional set and the pointwise [`Good`](../KSRefinement/Observe.lean) bound on its complement, uniformly in the finer cutoff.
* The coupling and regularity cutoff are positive, the preliminary cutoff is at least the ordinary cutoff, the error prefactors are nonnegative and the exceptional-set rate is positive.

This criterion constructs the comparison of laws and the convergence argument without requiring a separate `Construction` or `Histories` witness. The concrete system, single-step tests and successful fields remain to be supplied from the physical data.

## What the audit means

[`Audit.lean`](../Audit.lean) checks logical dependencies. A verified implication can still have strong analytic premises. For example, the absence of extra axioms in `trace_refinement` says that Lean checked the deduction for every supplied `Construction`. It does not imply that a `Construction` exists. See [verification notes](Verification.md).
