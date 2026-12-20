# Mathematical change log

The original draft of 13 December 2026 is available in [commit `cd5cc7a`](https://github.com/YuTong94/LatticeDiscretizationLGT/commit/cd5cc7a693513104bdac05c2480533a42b8e4fd6). The SHA-256 of the TeX source is `77c3644f278855c2ebebbefdb23b54c5fc04395594cff75047541047fd8fa601`. The PDF has SHA-256 `60ba9b6b198fefa64409d7683656587a46c008acb3ac11ad339f56076f383ff0`. The [paper checker](../paper/check.py) uses the digest of the original statement through (P) and the [original labels](../paper/original-labels.txt), in source order. Section and equation identifiers below refer to the original unless indicated otherwise.

## Extension to different real times

[Theorem 1.2](../paper/sections/01-model.tex#L165) and the current §§11–12 follow [the real-time proof](../KSRefinement/RealTime.lean) added in `22ccb65`. They occupy new sections after the proof of (P). The archived §§11–12 discussed an alternative response argument and a question about improving the rate. Those topics remain outside the paper. The [proof map](RealTime.md#proof-map) matches the new sections to equations (1)–(13) of the research note `KS_real_time.tex`.

* **Statement.** Equation (1) of the note was a conditional comparison for $m\ge2$. The paper also treats zero and one insertion and derives the Euclidean inputs from the same physical data as (P). Each flowed rectangle has an independent real time, with no change to operator order. One continuous complex limit works on all bounded time boxes. The bounds against every finer level and that limit use $1+\lfloor m/2\rfloor$ iterated logarithms for $m$ factors. On the diagonal they agree with the original quantities, so the single-logarithm estimate still applies.
* **Euclidean comparison.** [Section 11](../paper/sections/11-euclidean.tex) allows zero gaps and a full turn of the Euclidean time circle. It compares products on one common grid. For the increment bound, both fine slices are compared with a single time-zero coarse field in the same spacetime gauge. This second comparison uses a cell chosen from the displacement.
* **Continuation.** [Section 12](../paper/sections/12-real-time.tex) first treats two factors by pairing energy transfers. The proof for general products uses a fixed grid length $2D$ with $4mD<\beta$, leaving heat time for the domains of the Euclidean evolutions. The common coefficients come from interpolation, propagation of smallness and Hahn–Banach. This replaces the note’s finite Blaschke construction. Advancing at both ends, including a split at zero in the last even step, costs one logarithm per pair. A [separate scalar argument](../KSRefinement/RealTime/Result.lean#L19) verifies the same comparison.

The new result leaves [the equal-time statement](../KSRefinement/PaperStatement.lean) intact. The fixed-lattice proposition is now Proposition 1.3. The numbered changes below document the earlier revision of the equal-time proof.

## Invariants of the revision

* The physical data, periodic square, Gauss law, full link Hilbert spaces, coupling and both Hamiltonian coefficients remain as in §1.1. The same plaquette potential generates the flow in the Casimir metric.
* The observable is the normalized physical thermal trace of the product of flowed Wilson multipliers in §1.2. A single initial spatial slice is used at each level. Contours lie on the initial grid and each flow time is positive and fixed.
* Both bounds in §1.3 hold with the same constants for all finer dyadic levels and for the limit. The statement retains the exponent $10^{-11}$. The library also contains a separate sharper bound.
* The [model audit](ModelAudit.md) explains how the formal definitions realize these conventions. No estimate on the renormalization, reconstruction or flow is a hypothesis of the physical theorem. The original equal-time statement is unchanged.

## Physical statement and normalization

### 1. Pauli rotations and the link metric, §§1.1–1.2

The new proof evaluates the quaternion representation on the three axes and compares it to the stated Pauli matrices. The axes correspond to the opposite signs in reversed order. After this explicit change of basis, the one-parameter subgroups agree with the prescribed exponentials. Squaring cancels the signs, and summing removes the permutation. The signs also cancel between a directional derivative and its tangent vector in the gradient. This explains the coordinate change while retaining the original left multiplication convention, the factor four and the physical clock. See [PaperPauli](../KSRefinement/PaperPauli.lean), [PaperHamiltonian](../KSRefinement/PaperHamiltonian.lean), [PaperFrame](../KSRefinement/PaperFrame.lean) and [PaperFlow](../KSRefinement/PaperFlow.lean).

### 2. A statement with the two operator traces, §§1.2–1.3

[PaperTrace](../KSRefinement/PaperTrace.lean) spells out both diagonal sums, proves simultaneous convergence in arbitrary countable bases and positivity of the denominator, and checks normalization on the empty product. [PaperStatement](../KSRefinement/PaperStatement.lean) binds the four physical parameters, initial period and list of contours explicitly. The bases in the numerator and denominator may even differ. Their common sums identify this quotient with the original one. This is an equivalent formulation of (P) plus properties of its traces, with no change in the physical observable or its modulus.

### 3. Connected correlations, §1.3

The two-loop estimate extends to all joint cumulants by the finite partition formula and telescoping. Positions in the list are distinguishable even for repeated observables. This consequence uses the same exponent and permits different constants. See [PhysicalConnected](../KSRefinement/PhysicalConnected.lean) and [PhysicalCumulants](../KSRefinement/PhysicalCumulants.lean).

### 4. The common scale and the final estimate, §10

The [new proof](../paper/sections/10-comparison.tex) chooses the common comparison lattice using a floor before selecting the finer cutoff. Writing the difference of the two levels as a remainder plus full groups gives uniform constants even when the finer cutoff is arbitrarily small. The proof accounts for the spatial number of links in the stability estimate and separately bounds the expected discrepancy and the probability of leaving the good set. It restores the side length in the logarithm. The separate Lean improvement of the exponent is omitted from the paper. The [comparison guide](Comparison.md) gives the corresponding Lean estimates.

### 5. Scope and references, §§11–12

The alternative proof and the open question in the archived §§11–12 are outside the revision. The closing notes describe the provenance and checking of the main argument.

### 6. A fixed-lattice proof of the spacetime identity, §1.4

The new derivation starts with the electric energy on polynomials. It bounds spectral multiplicities and the high-degree tail of every interacting eigenfunction, giving an absolutely convergent heat expansion. The paper uses the standard bounded perturbation and variational theorems at a fixed spacing. The [formal construction](FiniteLattice.md) proves the needed spectral facts using a compact resolvent and finite cutoffs. Both arguments use positivity and composition to show strict positivity and integrate the temporal links exactly. No estimate of this subsection is used as a bound uniform in the spatial cutoff.

### 7. Every finite order of (K1), §2

The new [uniform kernel proof](Microscopic.md#every-finite-transport-order) uses the exact heat semigroup and a free copy of one link to estimate cutoff errors. It gives the separate power and exponential terms of (K1) for all orders, including zero. The constants also precede the coupling and spacing, with the same dimensionless variance. The fourth-order specialization used to prove (P) is definitionally the previous candidate. The new theorem imposes no condition on the product of the volume and the probability of a large fluctuation.

### 8. The factor of 16π², §2

[The chart calculation](ModelAudit.md#haar-probability-and-short-time-units) determines the absolute constant in the probability density at the identity. Earlier proofs needed only that the constant was positive and independent of chart width. The direct statement [Paper.K1](../KSRefinement/PaperSlab.lean) now includes the same numerical prefactor as the paper for every finite order. The result agrees with the original normalization.

### 9. Global minimization on a short slab, §2

[The chord comparison](Microscopic.md#why-the-phase-is-a-minimum) proves a strict action gap against arbitrary continuously differentiable competitors with fixed endpoints. It replaces the original compactness argument and the speed bound on every hypothetical minimizer. The only small velocity used belongs to the constructed stationary path. The numerical comparison has the same constants in every volume, and gives the requested phase as the actual minimum.

### 10. The natural variational domain, §2

[The finite-energy extension](Microscopic.md#finite-energy-paths) removes the need to choose a smooth approximation of a competitor. Integration by parts follows by Fubini on the time triangle. The proof checks the same gap against every integral representative with square-integrable velocity. It identifies the phase on the very endpoint window used in (K1). This includes any path that might lower the finite action in the original variational formula.

### 11. A semigroup proof of the short-slab expansion, §2

[The revised argument](../paper/sections/02-slabs.tex) uses the quaternion boundary problem and the smooth product cutoff. The symmetric splitting gives the exchange price directly from the change in the two adjacent plaquettes. The argument gives a per-link exponential error before summing over the volume. Item 24 records the real estimates used in the paper.

### 12. Full range of gradient exponents, §3

The original bound (G3) allowed every exponent strictly between zero and one. The cutoff proof used only one half. [The additional proof](Gaussian.md#localization-composition-and-cutoff-comparison) uses the two inverse powers of the tent in each coordinate and takes the fractional moment before summation. Neither the domain of momenta nor the exponential decay rate depends on the exponent. The comparison of two cutoffs still uses one half and the same quarter power.

### 13. Gaussian normalization, gauge and composition, §3

The revision gives the magnetic multiplier of the exact slab and its electric coefficient $1/c$ before any multiscale estimates. The longitudinal sector contributes only electric energy. The transverse formula extends through zero spatial momentum by entire series. A principal-mode right inverse and an exact face-average identity give both inequalities for the effective curl, including zero frequency. Testing the homogeneous saddle equation with the gradient of the projected divergence eliminates the auxiliary gauge term directly.

For (G6), averaging the fine solution removes the constraint error. Restriction is recovered by a first-order bound at the end. The physical-space test uses the multilinear interpolation whose adjoint gives the tent factors in the checked alias sum. The proof of the local comparison counts low aliases before estimating the high-frequency tail, yielding the same quarter power. The [operator version of (G4)](../KSRefinement/GaussianFieldComposition.lean) justifies the interchange of the two covering-lattice sums on all bounded fields, including periodic ones. Neither the half-open cell assignment nor its normalization changes.

### 14. Fixed-ratio geometry and coarea, §§4.1–4.3

[The conditional comparison](../paper/sections/04-renormalization.tex) uses $\mathcal N(r)=(L/r)^2\beta/(cr)$ for the number of spacetime vertices, reserving $N_a$ for one spatial side. The regularity threshold remains a plaquette bound of order $(Gr)^{49/100}$. The chord corresponding to a Casimir distance $d$ is $2\sin(d/4)$. A density on the entire rough output image explains the equivalence of strict and closed cutoffs up to null sets.

The dyadic differential has a compact right inverse built from two values on each fine line, followed by a gradient correction. The determinant of the moving-level chart is now computed using fixed tangent coordinates pointwise. Derivatives of the chosen frames enter a triangular block and leave the determinant unchanged. The [formal coarea calculation](Uniformity.md#coarea-in-logarithmic-coordinates) proceeds through an integrated identity, then a continuity argument at the actual output. The paper retains the second-order remainder of (7). Lean proves the slope limit and the same interior margin needed for the actual integral.

### 15. Radial integration and the action recursion, §§4.4–4.7

The [checked recursion](LoopCoefficients.md#connected-contractions) applies (11) to a derivative integrated along a ray. Each operation gains at least one power of the coupling. This gives the same fifth-order remainder, with a bound per site from a single fixed paired coordinate. The explicit correction in (12) stays in the paper as a check on the sign of the forward Jacobian and the first variance term. The stationarity argument in (14) concerns the total energy. No individual site is assumed stationary.

The paper retains all fixed comparison exponents below one quarter in (18). The formal construction uses one eighth. It allows a change of spatial decay weight across the finite list of degrees, with a common positive final weight over all depths. This distinction does not change either estimate in (P).

### 16. Backward sampling, §4.8

The trial history starts with the actual conditioned terminal law. The ratio comparison applies only to the conditional kernels below this terminal field. Thus the error in a nonnegative expectation is multiplicative. The [verified sampling procedure](Slice.md#quantile-coupling-on-a-shrinking-box) uses coordinatewise clipping for this step. The radial version in the paper has the same local slope control. Both retain the fixed smooth cutoff for computation of the density coefficients.

### 17. Coercivity with different root gauges, §5

The proof tracks the factor in front of the fine curl sum from the tent weights to the positive assigned energy. The two ordered strips give an even smaller polynomial loss in the change of root in (F). Both powers are summable with the stated exponential weight. The normalization argument keeps the conditional law and the stopped subprobability measure separate throughout.

### 18. First failures on the physical histories, §6

[The full bound (R4)](Comparison.md#uniform-first-failure-through-every-tested-level) keeps the power $1/50$ from the chessboard recursion. The new statement identifies the exceptional event by a plaquette inequality on the raw iterates and quantifies the constants before either of the two cutoff levels. It also covers a microscopic level that already equals the terminal one. The paper's prefactor of the cube of the side is absorbed by reducing the positive exponential constant. The exponent and the observable in (P) stay unchanged.

### 19. Bounded labels on the periodic board, §6

The [operator inequality](Comparison.md#reflection-with-bounded-functions) now includes complex half-space observables. The proof of the chessboard inequality permits an arbitrary finite label set and three independent even tile counts. It regularizes the positive weights in the maximization, leaving the tests and measure unchanged. This also proves the inequality when some constant assignments have zero probability. Reflection positivity is invoked only for the unrestricted exact measure.

### 20. The gap between tested scales and the initial moment, §6

[The revised removal argument](../paper/sections/06-chessboard.tex) gives the deterministic chord loss even at singular averages. It applies both chessboard inequalities before restricting the original measure. With a gap of 200 steps the cutoff exponent gives a factor 16, enough to cover the eight missing factors. Simultaneous induction on the current failure probability and the cumulative sum absorbs the polynomial count.

The microscopic proof now averages one magnetic insertion time and uses the exact radial generator. A positive product polynomial controls the full partition function by comparison with the invariant constant function. The product polynomial itself need not be gauge invariant. The final choice of a single proof is recorded in item 23.

### 21. Contour conventions and the type of (P), §1

[PaperContour](../KSRefinement/PaperContour.lean) verifies the change of mesh, including both physical side lengths and the unchanged flow time. For any cut of a closed path into two pieces, `Paper.contour` compares the two choices of base point and both orientations at the same flowed field. The proof uses the real part of an inverse unit quaternion and cyclicity of the two-factor trace. This covers a cut in the interior of a side as well as at a corner.

Two independent type checks in [Audit.lean](../Audit.lean) now expand the numerator and denominator in the physical Hilbert space and require the estimate with all four basis choices from just the original data. They fix the real exponent to $1/100000000000$ and the common constants and limit before either cutoff. The proofs of existence, convergence of the sums and positivity of the denominator remain in [PaperTrace](../KSRefinement/PaperTrace.lean).

### 22. The main argument and its statement, §§1 and 10–12

The publication revision now reproduces the statement of (P) and its boxed inequality verbatim from the archive. It keeps the positive-time insertion and the same limit bound with $\kappa=10^{-11}$. The [checker](../paper/check.py) compares that text, fingerprints the physical definitions through the rate, and requires an explicit [reason](../paper/omissions.tsv) for every archived label removed. In a separate copy, changes to the finer-level quantifier, exponent, flow time, half trace, magnetic coefficient and flow coefficient each failed the check. Changing an omitted label and citing a nonexistent theorem also failed.

Section 10 ends the equal-time proof at the stated rate. It omits the connected-correlation and stronger-rate corollaries, a variable-rate discussion, the conditional response approach and the speculative power-law argument. The separate Lean results for cumulants and the larger exponent remain in the library. Section 1 uses the coordinate product rule for the Casimir and the verified electric lower bound $Gd/8$ outside degree $d$. No decomposition into spins or formal passage of a heat multiplier to the continuum enters the proof.

### 23. A single heat kernel argument and the periodic gauge, §§6–7

The restriction is the open Wilson cost test with exponent $49/50$, including its boundary in the failure event. Section 6 uses the half-slab product $D_u=e^{-uV}P_u$ and its transpose. The verified [operator estimate](../KSRefinement/HeatStep.lean), [uniform kernel convergence](../KSRefinement/HeatTrotter.lean) and [event limit](../KSRefinement/HeatEvents.lean) give reflection positivity on the original law. Jensen's inequality for a finite product supplies the magnetic suppression. The [fixed two-link spectral estimate](../KSRefinement/HeatSupremum.lean) costs at most a logarithm per link. This suffices for the same initial moment, with no sharp free-density power. Polynomial evaluation at the identity gives the norm bound for the partition function. The bridge alternatives have been removed.

The terminal gauge proof now uses the [chordal gauge](../KSRefinement/GaugePeriodic.lean), including (U1) in chordal distance. It extends the grid data by finite packing and inversion without passing to interpolated boundary maps. The [measurable choice](../KSRefinement/GaugeSelection.lean) uses strict inequalities on the retained physical grid. In §10 the citation is to the [initial connection](../KSRefinement/InitialConnection.lean) satisfying $\|A_S\|_\infty\le C S^{-4/5}$. The local axial frame of (U1) by itself would not give a global logarithm.

### 24. Real estimates at the required transport order, §2

For (P) only the phase and five signed transport terms enter the initial action. The revision takes $J=4$ in [Paper.K1](../KSRefinement/PaperSlab.lean). It uses the stationary short solution directly and drops the global-minimum digression, the Van Vleck interpretation, the free kernel series and the absorbing-boundary comparison. The already verified [finite-energy minimum](Microscopic.md#finite-energy-paths) and [other transport orders](Microscopic.md#every-finite-transport-order) remain in the library.

* (K2r) uses [agreement of the six site assignments on periodic boxes](../KSRefinement/TrackSlabBox.lean) and [uniform real derivatives](../KSRefinement/TrackSlabJets.lean) through order thirteen. It replaces the archived connected expansion with complex plaquette couplings. The extraction of the actual coefficients uses these real bounds.
* (K3r) compares quaternion velocities and positions on the unit time interval. The relative logarithm is taken on the left, $Y=\log(BA^{-1})$, matching the terminal derivative convention.
* (K5r) bounds the oscillation and differentiated sums at a [fixed link](../KSRefinement/TrackOscillation.lean). The proof pairs nearby roots and estimates the remaining sums separately. This supplies the cutoff estimate and the single volume factor in (K6) with no complex analytic estimate.

The proof of the exchange bound uses the splitting from §6.1. That splitting depends only on the fixed-lattice kernel construction in §1.4. Thus the forward reference creates no circular dependence.

### 25. Gaussian comparison on the actual grids, §§3–4 and 10

The first variations of the short stationary path give two link velocities and a spatial flux. Section 3 takes their [integrated quadratic energy](../KSRefinement/EndpointPower.lean) and uses the [two endpoint moments](../KSRefinement/PinnedOscillator.lean) without division by the spatial frequency. The factor in the coefficient at a microscopic site is $t^3$ in output units. Each angle contributes $t^2$ and the action contributes $t^{-1}$. The bilinear coefficient includes the factor $1/2$.

* The inverse estimate uses square-summable data. The analytic strip argument uses [persistence of a lower bound](../KSRefinement/StripInverse.lean) and the [half-derivative moment](../KSRefinement/StripSummation.lean). The comparison only needs Hölder exponent $1/2$.
* (G5r) bounds the magnetic weight. For (G6) the [vertex-weighted sum](../KSRefinement/DyadicResidual.lean) pays for one fine difference. The [gauge estimate](../KSRefinement/DyadicGauge.lean) uses the exact sum of the vertex weights. This removes the multilinear interpolation argument.
* The [assigned energy](../KSRefinement/RootEnergy.lean) compares the three channels on a parent and its eight children. With weight sufficiently small, the [array bound](../KSRefinement/GaussianCoefficient.lean) has exponent $3/16$ uniformly over both initial dyadic depths. This is the exponent chosen by [the orbit construction](../KSRefinement/OrbitConstruction.lean). The working exponent in §§4 and 10 is $1/8$. Neither specialization changes (P).

### 26. Strict regular set and the constrained minimum, §§4.1–4.3

The regular input is the [open Wilson cost event](../KSRefinement/RegularEndpoint.lean). Its chord radius is $\sqrt{2\alpha}\,(r/L)^{49/100}$. The [actual schedule](../KSRefinement/CanonicalSchedule.lean) enlarges only the input of a short first step. The [Taylor cut](../KSRefinement/TreeAmbient.lean) tests the initial vertex of each link on the cover. The [omitted power](../KSRefinement/OmittedPower.lean) absorbs the logarithm separately in each argument. The proof no longer uses equality of open and closed cutoffs.

At fixed ratio the [transported finite section](../KSRefinement/TwistedIdentity.lean) and [small defect bound](../KSRefinement/SmallPlaquetteGram.lean) give the constraint Gram gap. For (6) the integrated change of variables is followed by a [continuous slice representative](../KSRefinement/SliceDensity.lean), [moving-center evaluation](../KSRefinement/MovingHaar.lean) and [monotone approximation](../KSRefinement/SharpBlock.lean). This justifies evaluating at the actual output without differentiating a moving reference.

The [localization](../KSRefinement/LargePenalty.lean) uses a penalty on the free Hessian, followed by restriction to the tangential space and the normal Gaussian. The estimate (7r) uses the [interior comparison](../KSRefinement/InteriorPlaquette.lean) with a tapered Gaussian input. For each fixed ratio the error can be made an arbitrarily small multiple of the coarse curvature. The [margin](../KSRefinement/NonlinearMargin.lean) first fixes the grouping using only the aspect and the Gaussian curl estimate. Only then does the proof require small curvature. This gives the half-radius margin used in the integration. No specified second-order remainder at arbitrary regular outputs is needed for (P).

### 27. Integrate the actual fiber and identify its coefficients

Section 4.4 now separates the conditional quantile bound from the two probabilities in the chart comparison. The auxiliary normal window contributes a scalar factor. A product lower bound controls the logarithms even when neither probability is close to one in large volume. Ten absolute derivative rows give the error per coordinate by expanding moments under the normalized tilt. The ordered contractions then identify the coefficients at fixed volume by uniqueness. Their first paired coordinate specifies the output site. The independent first-correction calculation in the original variables has no use in the proof of (P) and is omitted.

The error remains of order five per input cell, and the strict cutoff, actual output fiber and normalization in (P) are unchanged. The scalar smooth extension is used only on the Gaussian side of the calculation. Rotation of the contracted coefficients requires equivariance near zero.

### 28. Close the recursion by changing one Taylor degree at a time

Sections 4.5–4.7 use the physical one-step construction. They separate the absolute derivative estimates in the integration coordinates from background derivatives on increasing cubes. Interpolation and the missing directions on small cubes yield the weighted arrays. The comparison between tori now uses partial copies, the exact gradient identity in the quadratic chart and the rectangular equation for the positive square roots.

Equation (14) subtracts the reference first variation at each site. Its total is zero by stationarity, and the sitewise difference after the subtraction is of sufficiently high order to identify (15). The earlier envelope formula is unnecessary. The induction retains the complete microscopic tensor at ratio one. At every other ratio each entry is filled by a single linear recurrence with the previously computed outputs as forcing. The allowed losses in comparison exponent and spatial weight occur only over the finite list of degrees. Equation (17) controls the entire propagation at one degree without such a loss.

The comparison in (18) starts from arbitrary dyadic incoming ratios and a common number of full groups. It uses the unnormalized endpoint estimate before Section 6 and positive retained mass from that section when normalizing. It gives the required exponent one eighth. No change is made to admissible starting grids or to the observable.

### 29. Compare reverse kernels as measures

Section 4.8 uses the two-sided event bound proved by restriction, pushforward and conditional disintegration. This supersedes the pointwise history ratio and the radial sampling variant discussed in entry 16. The sharp displacement estimate uses coordinatewise clipping. It includes the finite-box error until the physical relation between the mesh and period makes that term smaller than the shrinking radius. The constant in the total variation error counts all scalar free coordinates.

For each fixed past and admissible output gauge the quantile function is measurable in the fresh normals. The proof does not assume a jointly measurable selection of gauges and quantile functions over the whole history. The argument in Section 8 can consequently use the conditional probability transfer proved for these one-step draws.

### 30. Use the relative trial action and an explicit Haar lower bound

Section 5 recovers the curl directly by averaging the two cube offsets and the two in-plane steps. Their normalization gives exactly the fine-cube average in the assigned energy. Equation (F) now uses the verified fourth power and the local Wilson cost including all periodic multiplicities. The three colors are compared in the same transported frame.

For the convention in (2), the action multiplied by the coupling is bounded above and below by positive multiples of the Wilson cost. This controls the exponential numerator without a volume error. The denominator uses the smaller set where each chord is at most twice the inverse spatial side. A finite partition of the four quaternion coordinates bounds its Haar measure without an asymptotic volume formula. Equation (R) uses the spatial side directly, with the physical length absorbed into the constant, and holds for the unnormalized measure even at zero mass.

### 31. Use the joint normal estimate and a conditional transfer

Section 8 now states the simultaneous estimates for the actual finite Wilson stencil on the two aligned spatial slices, including signed first differences. The heat mismatch has the verified power 149/1000 at the single required time. The bounds apply on one normal event for every choice of the terminal field and step errors within (T3). The insertion into the flow will use only this case.

The proof compares the values of the reconstruction with derivatives on commensurate cubes, cancels the connector gradient and keeps the quadratic fluctuation and the finite-period error. It takes even moments of the normal coefficients using the adapted integration-by-parts argument. Spatial column sums give the required heat gain, and the two time maxima use the derivative estimates. This removes the separate covariance assertion (T4) and the covering-net proof. Conditional probabilities transfer the final Wilson event, without a jointly measurable coupling of histories. These changes preserve (P) and remove stronger intermediate assertions not needed by the flow.

### 32. Isolate the Wilson bound used by the proof of (P)

[WilsonSpatialEstimate](../KSRefinement/WilsonSpatialEstimate.lean) now states the pointwise bound before increasing its right hand side to fit the more general comparison. The theorem `KS.SpatialFlow.Local.heat_to_loops` chooses the constant before either level and uses the joint prepared data at $\delta=b^{1/10}$. The conclusion is $\exp(K^{1000000})\delta^{17/100}$ with $K=C(1+M)$ and $\delta K^{12001}\le1$. The proof already handles the linear mismatch and both discretization errors. Factoring out the sharper bound leaves the observable and the hypotheses of (P) unchanged. [Audit.lean](../Audit.lean) checks that the proof of (P) depends on this theorem.

### 33. Follow the finite-lattice Wilson proof through every observation

[Section 9](../paper/sections/09-flow.tex) specializes (H1) to the two prepared heat tests and the linear comparison at $\delta=b^{1/10}$. It uses the sharp conclusion from item 32 for (H2). It states the Taylor estimates only on the fixed ball, includes the mesh term in (H5) and uses the two differences in (H7). The heat error in (H4) is estimated in the integral equation. This leaves just the nonlinear defect in (H9). In (H10) the value and one weighted difference are compared from $\delta$ through $\tau=K^{-60}$.

The final propagation now uses the [covariant lattice estimates](WilsonFlow.md). In the revised paper (H11) denotes the velocity defect for the product of fine links on each coarse bond. It replaces the archived continuum comparison. Smoothing begins at $\tau/2$, the two frames are fixed at $\tau$, and the relative frame compares the coarse path against the blocked fine path. The trace is unchanged at each observation. The argument uses no continuum solution and works for arbitrarily many fine links per coarse edge.

### 34. Estimate the probability of the observable error itself

[Section 10](../paper/sections/10-comparison.tex) now applies the conditional comparison to the measurable event that the physical discrepancy exceeds $D_*(y,z)$. The theorem `KS.PhysicalParameters.Trajectory.observable_tail` in [PhysicalComparisonBounds](../KSRefinement/PhysicalComparisonBounds.lean) supplies this event, its trial and physical tail bounds and (L2) with one set of constants. The joint comparison projects the resulting mean bound. No joint choice of quantiles or frames on the entire history space enters the argument.

The law comparison in (L1) uses the common exceptional exponent $1/200$, allowed by (R4). The bound $B e^{-x/32}$ is unchanged. The upper and lower cutoff levels depend only on the coarser microscopic level. Both estimates in (P) keep the original exponent $10^{-11}$. The [index](Correspondence.md) requires theorem references for every label in the main proof.

### 35. Obtain the physical trace from continuous rows at half time

[Section 1.4](../paper/sections/01-model.tex) follows the polynomial projections for the resolvent, the [eigenvalue sum](../KSRefinement/SpectralSum.lean) and the continuous representatives. The minimum principle is applied to finite spectral sums. The full heat series is used for the continuous kernel. Neither step needs pointwise differentiation of the infinite physical series.

For each positive number of slabs, [equality of the invariant rows](../KSRefinement/HeatComposition.lean) holds at all endpoints for almost every initial configuration. This allows evaluation on the diagonal. [Parseval at half time](../KSRefinement/Parseval.lean) gives the density there, and [absolute summability](../KSRefinement/GibbsTrace.lean) permits independent bases in the two sums. This is the original thermal trace with the same insertion.

The [index](Correspondence.md) now distinguishes all named paragraphs. A single heading label was inserted in the reviewed model block. Deleting it gives the previous block byte for byte, including (P). The checker still compares the theorem verbatim with the archived manuscript.

### 36. Identify the two traces of the flowed observable, §1

Starting from the positive-link operator, [the path proof](../KSRefinement/PaperLink.lean) composes the defining matrices on two-component wave functions in traversal order. Each path acts by a norm-preserving multiplier. Coordinate injection and projection recover the two diagonal entries, so the half trace produces the scalar loop operator. On the physical sector the product of these scalar operators agrees with the insertion used in (C), for every finite list. The trace against the Gibbs operator is a separate sum over a physical basis.

[The Haar check](../KSRefinement/PaperHaar.lean) identifies the probability in quaternion coordinates with the invariant matrix probability. [The contour check](../KSRefinement/PaperContour.lean) proves that choosing the initial representative of a signed base coordinate commutes with dyadic subdivision. This keeps the choice of contours independent of the level. The statements of (H), (W), (C) and (P) are unchanged.

### 37. Account for the two time scales when setting the side to one, revised §1.5

[The unit conversion](../KSRefinement/PaperUnits.lean) now starts from the Hamiltonian and the nonlinear flow. The Hamiltonian at spacing $r/L$ with coupling $GL$ is $L$ times the original differential expression. The rescaled time evolution satisfies the test-function generator equation and therefore gives the required heat kernel. The time subdivision has identical slab factors because the inverse temperature is divided by $L$. Uniqueness of the spatial flow gives the same insertion after dividing each observation time by $L^2$.

The normalized trace, aspect ratio, bare coupling and logarithm in (P) agree exactly before and after this change of units. No large-volume limit or uniformity in the physical parameters is required.

### 38. Choose a common cutoff for conditioning and first failure, revised §§4 and 6

[The joint estimate](../KSRefinement/PaperHistory.lean#L97) fixes the grouping and both cutoff coefficients before either microscopic level is chosen. The same choices work for the total variation bound on conditional laws and the probability of a failed test. This rules out the possibility that separate existence proofs require incompatible preliminary cutoffs.

The conditioning event is the complement of a measurable union of failures in the original law, including failures at equality. The probability estimate makes the retained mass strictly positive. The pushforward comes after conditioning. [Section 4](../paper/sections/04-renormalization.tex) first compares unnormalized restrictions. [Section 6](../paper/sections/06-chessboard.tex) uses this comparison to control failures, which then justifies normalization in §4.

Proposition 6.1 states the bound at an arbitrary chosen endpoint. The event includes every test through that endpoint, even when the input and output levels coincide. The simultaneous induction on the cumulative sum at all steps is unchanged. Section 10 needs the terminal bound twice, at $b$ for the laws and at $S$ for the observables. The powers $1/8$ and $1/50$ and both estimates of (P) are unchanged.

### 39. Specify the domains of the short-slab estimates, revised §2

[Proposition 2.1](../paper/sections/02-slabs.tex) separates two uses of uniformity. Agreement on matching boxes gives [exponential locality](../KSRefinement/TrackSlabBox.lean#L81) for the two spacetime tori with independent side counts. The Taylor calculation uses [derivatives at the root of a periodic cube](../KSRefinement/TrackSlabJets.lean#L60) with the cover logarithms read in centered representatives. The order is fixed at fourteen, as in [the construction of the background bounds](../KSRefinement/TrackAssignment.lean#L44). This gives the thirteen derivatives needed on the cover. Only the auxiliary approximation uses cubes. The physical spacetime lattices retain their prescribed spatial and temporal periods.

## Scope of the machine checks

The axiom and dependency tests cover both physical theorems, the two alternative continuation proofs and every cited declaration. The [kernel report](KernelChecks.md) distinguishes the pinned elaboration, rechecking across versions and independent checking. The dependency audit excludes the response argument from §11 of the archive. The Euclidean comparison in the present §11 is used by the real-time theorem.
