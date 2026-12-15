# Rooted coefficients of the grouped shell

[Tile.physical_formula](../KSRefinement/RootFormula.lean) proves the site sum in (13) for the actual grouped chart. It assumes a regular interaction, a positive coupling parameter and a positive width parameter. One lower threshold on the coarse level works for every time period, every ratio, every allowed grouping length and all fields in the retained coarse support. The functions are evaluated before the local Taylor expansion in the background.

## Connected contractions

Let $V_t=\sum_{m=0}^4 t^m v_m$ and use $\langle\cdot\rangle$ for expectation in the normalized tilt by $\exp(-uV_t)$ of the Gaussian with variance $t>0$. For a bounded smooth insertion $F$ write

$$
B_iF(w)=\int_0^1\partial_iF(sw)\,ds.
$$

[Radial differentiation](../KSRefinement/RegularTest.lean) and [integration by parts](../KSRefinement/ShellContraction.lean) give the exact recursion

$$
\langle F\rangle=F(0)+t\sum_i\langle\partial_i B_i F\rangle
-u\sum_{m=0}^4t^{m+1}\sum_i\langle (B_iF)\partial_i v_m\rangle.
$$

Each application either pairs two derivatives of the current insertion or joins it to a new differentiated vertex. A [word](../KSRefinement/ContractionWord.lean) $w$ records the ordered coordinates and which vertices are attached. Write $n$ for the word length and $q$ for its number of attachments. Starting from $v_m$, the total power is $d=m+n+\sum j$, with the last sum over the orders of the attached vertices. In particular $q\le n$. If $n>0$, both $m$ and every attached $j$ are strictly below $d$.

[Shell.Perturbation.formula](../KSRefinement/LoopFormula.lean) extracts the intrinsic coefficient at degree $d$ by summing the values at zero of exactly those words of total power $d$. Integration over $u$ contributes $(-1)^q/(q+1)$. The length-five residual has a bound of order $t^5$ for each finite shell. This identification can use volume-dependent bounds because uniqueness at positive variance identifies the coefficients with those in the [uniform fifth-order estimate](../KSRefinement/RegularShell.lean).

## Site assignment

The empty word contributes $v_d(0)$. [Shell.Perturbation.triangular](../KSRefinement/LoopRoots.lean) groups each remaining word at the anchor of the first paired coordinate. The result at each site is unchanged if the gradients of all lower-order potentials agree near zero. In particular the source is independent of the additive constants of the input potentials.

The [zero-coordinate identities](../KSRefinement/ChartRoots.lean) recover the constrained minimum and eliminate the normal penalty. The first loop includes diagonal entries of the Gram, hard correction and Morse logarithms and the scalar Haar terms. Each old fine root and each fine coordinate is assigned to the coarse cell containing its site. For $s=2^{i-j}$ the classical root receives the factor $s$ and the root at order $d+1$ receives $s^{-d}$. Lean verifies the coupling ratio giving these factors.

## Spatial tail of the paired coordinates

[Tile.ShellChart.pair_tail](../KSRefinement/ShellPairTail.lean) proves an absolute bound $D$ on each sum of nonempty words and a truncation error $D e^{-\eta R}$ if every paired coordinate is required to lie within distance $R$ of the root. The grouping and regular interaction are fixed. One pair of constants works for all periods, incoming ratios and fields on the chart. No minimum period is required.

The [coordinate estimates](../KSRefinement/SpatialJet.lean) attach a separate exponential weight to every derivative at the origin. Each new vertex can be [moved to the first coordinate](../KSRefinement/ContractionDecay.lean) at the cost of a fixed reduction in the exponent. There are at most four contracted pairs. The resulting [weighted absolute sum](../KSRefinement/ContractionSum.lean) factors into single-coordinate sums with bounds from torus growth.

This truncates the **summed coordinates**. [Localization on the covering lattice](#localization-on-the-covering-lattice) controls the dependence on the exterior background and on periodic winding.

## Comparison between boxes

[Tile.ShellChart.output_locality](../KSRefinement/BoxComparison.lean) proves that if two small-curvature backgrounds agree on the translated radius-$R$ box and both space and time periods of both tori exceed $2R$, then for each $\ell=0,\ldots,5$,

$$
|F_{\ell,z}(U)-F_{\ell,y}(W)|\le C e^{-\nu R}.
$$

The curvature threshold, positive rate and prefactor are uniform over the periods and the incoming ratio. The hypotheses on the fixed grouped chart are regularity of the interaction and adequacy of its hard-coordinate radii. The latter can be achieved by [the chart construction](../KSRefinement/HardJet.lean). The comparison is for the root assignment in the site sum, before expansion in the background. It allows the two gauge fields to differ arbitrarily outside the shared box, subject to the curvature condition.

### Scalar inputs for the comparison

[Tile.ShellChart.output_comparison](../KSRefinement/OutputComparison.lean) gives exponential control of all six output roots from the following data.

* Match shell axes within $R$ and scalar roots within $2R$ by bijections preserving the distinguished site. [Tile.Box.alignment](../KSRefinement/BoxAlignment.lean) supplies these maps when all periods exceed $4R$. The [coordinate identities](../KSRefinement/BoxCoordinates.lean) include equality after trimming common increments.
* Compare the classical density and Gram diagonal at the center. The Gram comparison is proved below.
* Compare the scalar summands of the tilt at common increments on the matched axes.

The proof uses [interpolation](../KSRefinement/MatchedInterpolation.lean) to compare mixed derivatives, with an [exponential tail](../KSRefinement/RootComparison.lean) for unmatched roots. A [termwise estimate](../KSRefinement/PairComparison.lean) requires at most $2(d-m)$ shell derivatives of an input of power $m$ in the coefficient of power $d$. [Counting the retained coordinates](../KSRefinement/PairLocality.lean) costs only a fraction of the available exponential rate. The two tori need not have the same periods.

### The Gram contribution

[Tile.ShellChart.gram_comparison](../KSRefinement/BoxGram.lean) proves an error at most $C e^{-\eta R}$ for the full Gram logarithm assigned to the center. Fix a grouped chart. Both coarse fields must have sufficiently small curvature and coincide on the translated box of radius $R$ on the cover. All four periods must exceed $2R$. The threshold, rate and prefactor are independent of the periods.

For matrices $A,B$ on two tori let $E,F$ be the [partial permutations](../KSRefinement/BoxMatrix.lean) identifying row and column labels in the common box. The [comparison](../KSRefinement/MatrixTransfer.lean) controls the absolute row sum of $AF-EB$, multiplied by the exponential of the distance to the boundary. It passes through products and inverses. The [constraint entries](../KSRefinement/BoxConstraint.lean) agree exactly four cells inside the common box at matching inputs. Applying this to both orientations gives the Gram matrix comparison. Integrating the [resolvent identity](../KSRefinement/LogTransfer.lean) for the matrix logarithm then controls each of the nine diagonal terms at the center.

### The constrained lift

[Tile.ShellChart.solution_transfer](../KSRefinement/ShellSolutionTransfer.lean) controls the solutions of (5) for approximate matching of the input coordinates throughout the domain used for the shell. This estimate also takes two fields with matching links and uniform bounds on their base constraint matrices. The latter bounds hold at small curvature by [base_rows](../KSRefinement/BoxGram.lean).

The [Gram inverse and normal section](../KSRefinement/BoxProjection.lean) bound the discrepancy of the orthogonal kernel projections. Copy a solution by setting it equal to zero outside the box. The nonlinear residual is [zero four cells inside](../KSRefinement/BoxSolution.lean) and bounded everywhere by the cutoff logarithm estimate. A [weighted inverse estimate](../KSRefinement/InteriorLipschitz.lean) with factor two now bounds the difference of the solutions using both the residual and the kernel coordinates.

### Incoming interactions

[Tile.Box.rooted_transfer](../KSRefinement/RootTransfer.lean) compares a planted density for any bounded tensor family and $|t|\le 1$, including a displacement error controlled by the interior weight. The [periodic representatives](../KSRefinement/BoxDensity.lean) place the two roots at the same offset in the cover. Removing a common tensor tail gives identical values. [Differentiating this equality](../KSRefinement/DensityTransfer.lean) bounds the discrepancy of the first derivatives by that of the two tails.

[Tile.Box.free_transfer](../KSRefinement/FreeTransfer.lean) compares the **full incoming gradient** with constants uniform in both periods and the ratio. It sums the two [decaying envelopes](../KSRefinement/InteriorEnvelope.lean) on their respective lattices and uses the free Hessian estimate for the displacement error. This controls the gradient before imposing the nonlinear constraint.

### The constrained gradient

[Tile.ShellChart.gradient_transfer](../KSRefinement/ConstrainedTransfer.lean) proves an interior estimate at pairs of points inside the two shell domains for any regular interaction. The additional [hard derivative control](../KSRefinement/BoxDerivative.lean) is constructed for every adequate chart. The exponent can be any positive rate bounded by the hard control rate and $\mu/12$. The constant may depend on the chosen bound for the weighted coordinate discrepancy.

The [Jacobian difference estimate](../KSRefinement/InteriorJacobian.lean) uses symmetry of the second derivative to move a changing coordinate into the column of a decaying matrix. [Tile.Box.HardControl.tangent](../KSRefinement/BoxTangent.lean) compares the transposed solution derivatives. The same file proves the transfer of the matrix logarithm giving the hard-coordinate contribution to the density.

### Classical output

[Tile.ShellChart.classical_output](../KSRefinement/ClassicalTransfer.lean) establishes the exponential comparison of the complete order-zero output density, including its scale factor $2^k$. This holds at sufficiently small curvature for a regular interaction and an adequate chart. Agreement on a box of radius $R\ge 0$ on the cover suffices when all periods exceed $2R$. The constants are independent of the ratio and both pairs of periods.

The [center estimate](../KSRefinement/CenterTransfer.lean) copies the second stationary point into the first lattice. It lies in the first chart when both curvature bounds are small enough. Its interior gradient is controlled by the constrained gradient comparison and stationarity on the second torus. For a minimum $x$, displacement $v$ and Morse coordinate $w(v)=S(v)v$, differentiating the energy identity gives

$$
\nabla f(x+v)=Dw(v)^\mathsf{T}S(v)v.
$$

[Inverse row bounds](../KSRefinement/MorseGradient.lean) on both factors control $v$ in the same interior norm. The constrained lift comparison and the planted density estimate then apply at the two actual minima.

### The Morse average

[Tile.ShellChart.hessian_transfer](../KSRefinement/HessianTransfer.lean) compares the Hessians at any two displacements in an interior ball that strictly contains the trimmed inverse coordinates. An [interpolation estimate](../KSRefinement/DerivativeTransfer.lean) along matched directions halves the exponent. Choosing the direction given by the signs in a single row controls the absolute row sum. This avoids counting all coordinates.

[Tile.ShellChart.average_transfer](../KSRefinement/AverageTransfer.lean) then integrates the discrepancy along the segments from the two minima. The same prefactor works throughout each segment because multiplying a displacement error by a number in $[0,1]$ preserves its bound.

### The Morse map and its Jacobian

The two tori can have different dimensions. A [rectangular Sylvester equation](../KSRefinement/MixedSylvester.lean) compares their positive square roots across the partial copy map. The [weighted estimate](../KSRefinement/MixedInterior.lean) uses distance on the product of the two index sets. This gives [forward comparison](../KSRefinement/ForwardTransfer.lean) and [inverse comparison](../KSRefinement/BackwardTransfer.lean) for the actual trimmed coordinates. Input values outside the common box may differ arbitrarily.

[Tile.ShellChart.jacobian_transfer](../KSRefinement/MorseJacobianTransfer.lean) compares the derivatives by interpolation. The [logarithm comparison](../KSRefinement/MorseLogTransfer.lean) controls each diagonal entry of the resulting logarithmic Jacobian, with exponential decay in the distance to the edge of the common box.

### Applying the comparison to the full coefficient

[FreeSiteTransfer](../KSRefinement/FreeSiteTransfer.lean) adds the two errors for the minimum and the trimmed inverse image, then controls the Haar logarithm on each link and the hard-coordinate correction. [ShellTermTransfer](../KSRefinement/ShellTermTransfer.lean) combines these bounds with the Morse logarithm and the inherited density. Every scalar summand now has a bound by a constant times the exponential of minus a positive rate times its distance to the boundary.

[Tile.ShellChart.matched_data](../KSRefinement/BoxComparison.lean) takes the paired coordinates within $R/3$ and the scalar summands within $2R/3$. The remaining distance to the boundary is at least $R/3$ for every summand. This supplies all hypotheses of the comparison across tori, including those used in interpolation of the mixed derivatives.

## Rotation of a rooted source

[Shell.loopSource_rotate](../KSRefinement/LoopRotation.lean) proves invariance of the rooted contraction sum under any orthogonal linear map that preserves the first-pair site. The two families must have the shell regularity bounds and agree after the change of variables on a neighborhood of zero. This last condition lets each side use its own global extension.

A [partial trace identity](../KSRefinement/SiteRotation.lean) cancels the rotation within a fixed site. It applies to each of the [two possible contractions](../KSRefinement/RotatedContraction.lean). The [recursion](../KSRefinement/ContractionBatch.lean) removes the last pair, updating the numerical weight for the degree and the number of attachments. The first pair alone keeps the site restriction.

### Gauge invariance of the physical coefficients

[Tile.ShellChart.output_gauge](../KSRefinement/OutputGauge.lean) proves that each output root is invariant under arbitrary periodic gauge transformations on a uniform small-curvature domain. The incoming interaction must be regular and its coefficients at the incoming ratio must satisfy `Trial.ColorInvariant`. [Tile.ShellChart.gauge_locality](../KSRefinement/OutputGauge.lean) extends the cross-period estimate to agreement after such a gauge change on the first torus.

The [constraint comparison](../KSRefinement/FrameComparison.lean) uses uniqueness of the small solution. The [stationary point](../KSRefinement/StationaryRotation.lean) is then identified by uniqueness of the stationary point in the other chart. The averaged Hessian, positive square root and [forward Morse map](../KSRefinement/MorseRotation.lean) transform by orthogonal conjugation. The [inverse maps](../KSRefinement/InputRotation.lean) agree in the transported coordinates near the origin. The [Haar density](../KSRefinement/HaarRotation.lean) is invariant on each individual link. The [potentials](../KSRefinement/TiltRotation.lean) therefore meet the rotation hypothesis for the connected contractions. Separate [diagonal traces](../KSRefinement/SiteJacobian.lean) at the minimum account for the first loop.

## Localization on the covering lattice

[Tile.ShellChart.Assignment.coverRoot](../KSRefinement/CoverCoefficient.lean) evaluates a rooted coefficient on small link angles on the cover. It is defined by a limit on cubic tori. The existence proof uses the Cauchy criterion and exponential comparison. The same estimate bounds the discrepancy from any periodic field with a common box. A common color rotation preserves the limit under the input symmetry assumption.

For a physical field $U$, [treeInput](../KSRefinement/TreeBox.lean) uses $\chi_{z,e}(U)$ when the initial vertex of the oriented edge has distance at most $R$ from the root and zero elsewhere. This convention agrees with the stored tensor radius. The frame is constructed on one additional layer of vertices so that both endpoints have the correct gauge. The [Taylor ray](../KSRefinement/CoverRay.lean) is the limiting function on $u$ times this array, for $0\le u\le1$.

For comparison exponent $\nu$, the [physical localization theorem](../KSRefinement/PhysicalRay.lean) chooses

$$
R=\frac{6}{\min(\mu,\nu)}(1+|\log t|).
$$

[The box fits](../KSRefinement/LogBoxScale.lean) at sufficiently large coarse levels, uniformly in the time period. Each input has norm bounded by a constant times $(1+|\log t|)^2t^{49/100}$ and can be made smaller than any fixed positive threshold. The periodic coefficient differs from the endpoint of the ray by at most $C e^{-\nu R}$. The value of the ray at zero depends only on the chart, ratio and loop order.

## From background derivatives to the trace estimate

A [site assignment](../KSRefinement/CoverCoefficient.lean) has the same total as the explicit site sum in (13) at each order on a fixed neighborhood. The direct assignment is a verified example with exponential comparison and gauge invariance. This definition allows changing the distribution of the classical energy among the sites.

[Axial.near_form](../KSRefinement/TreeAmbient.lean) evaluates the full tensor on the field truncated in the radius used in (3). Each omitted tuple has a zero argument. The sum of the identity and the three coordinate half turns is zero in the adjoint representation. Consequently [the first derivative](../KSRefinement/TreeSpin.lean) vanishes at zero whenever the limiting coefficient is differentiable and the incoming interaction has color symmetry.

For a given assignment [BackgroundBounds](../KSRefinement/AssignedTaylor.lean) asks for smoothness through $13-2\ell$ and a uniform bound on that derivative on a ball of bounded logarithm fields. [Identifies](../KSRefinement/AssignedTaylor.lean) asks for equality of the retained derivatives divided by $k!$ with the next tensors on finitely supported directions vanishing on the tree. The [radial derivative formula](../KSRefinement/RayDerivative.lean) applies even at the endpoints of the segment. Together with the cutoff estimate this proves [the Taylor segments and localization](../KSRefinement/AssignedSegments.lean). A single threshold and cost cover [all group lengths](../KSRefinement/AssignedSteps.lean).

[PhysicalParameters.assigned_trace](../KSRefinement/AssignedTrace.lean) uses these results in place of the preliminary and repeated localization hypotheses. The assignment, its comparison and gauge estimates, and the two derivative properties are bundled in **ShellChart.Matches**. Matching for the shorter groups is required only at incoming ratio one.

## A stationary correction for the classical energy

The formalization uses an alternative to the distribution of terms among sites in [equation (14)](../manuscript/KS_spatial_refinement_revised.tex). The [reference interaction](../KSRefinement/QuadraticInteraction.lean) keeps just the microscopic Gaussian entry at the incoming ratio. It is regular and inherits color symmetry. Write $x$ for the center of the full chart and $x_0$ for that of this reference chart, both in the ambient real slice coordinates. If $E_i$ and $E_{2,i}$ are the two planted energies at fine site $i$, the corrected contribution there, before multiplication by $2^k$, is

$$
 E_i(x) - D E_{2,i}(x_0)[x-x_0].
$$

[The sum of the subtracted terms is zero](../KSRefinement/ClassicalSlope.lean). The derivative of the total reference energy is zero at the reference center, as is the derivative of its normal penalty. This argument needs no stationarity statement about an individual site. [The corrected assignment](../KSRefinement/ClassicalAssignment.lean) has exactly the original total classical energy. The higher loop densities are unchanged.

[Gauge invariance](../KSRefinement/SlopeRotation.lean) follows by transporting the first variation under the common source rotation. [The paired segments](../KSRefinement/CenterGap.lean) joining each reference center to its physical center stay in the reference chart at sufficiently small curvature. Their discrepancy has the same exponential interior estimate as the two pairs of centers, with the smaller of their two rates. [Interpolation at parameter zero](../KSRefinement/SlopeTransfer.lean) gives an exponential bound on the difference between the first variations. [Collecting fine sites](../KSRefinement/CompensationTransfer.lean) preserves this estimate, so [stationary_control](../KSRefinement/StationaryCover.lean) supplies all covering-lattice hypotheses for this assignment.

## Passing background derivatives to the limit

[CoverControl.convergence](../KSRefinement/BackgroundLimit.lean) proves a criterion for uniform bounds on the covering lattice. On a ball of bounded logarithm fields suppose the periodic approximant on the cubic torus of side $i+1$ has Fréchet derivatives of orders zero to $n+1$ bounded by $u_i$, uniformly over the ratio and loop order. It suffices that the nonnegative sequence $u$ have the [subexponential growth property](../KSRefinement/Subexponential.lean)

$$
\sum_{i\ge0}u_i e^{-a i}<\infty\qquad\text{for every }a>0 .
$$

This includes any fixed polynomial in the volume. Consecutive tori agree on a box of radius $i/2$. Their values have an exponentially small discrepancy. [Dividing each difference by its derivative majorant](../KSRefinement/InteriorSequence.lean) gives common bounds for interior interpolation. Multiplying back still gives exponential decay through order $n$ on a smaller ball. The [local series theorem](../KSRefinement/LocalSeries.lean) differentiates the sum of consecutive differences on that ball. This also gives an [exponential bound on the remaining tail](../KSRefinement/InteriorLimit.lean), including derivatives in operator norm.

With $n=13$, [background_bounds](../KSRefinement/BackgroundLimit.lean) supplies the required Taylor remainder hypothesis. [periodic_iff](../KSRefinement/PeriodicIdentification.lean) proves that matching the tensors of the limiting function is equivalent to convergence of the corresponding derivatives at zero on cubic tori. The two finite-period inputs together suffice for **StationaryTensors**.

### Derivatives of the stationary center

[parameter_center](../KSRefinement/PeriodicCenter.lean) applies to the actual point used in the shell integral for any normed Banach parameter space, including the bounded logarithm fields on the cover. A joint bound through order $n+2$ for the constrained energy in the parameter and slice coordinate gives a bound through order $n+1$ for the center. The result uses the verified local uniqueness radius and the inverse Hessian row bound $W/(b/2)$ at the center. The cost [preserves subexponential growth](../KSRefinement/ImplicitBound.lean).

For an equation $P(y,f(y))=0$ the proof [selects the local inverse](../KSRefinement/SelectedGraph.lean) of $(y,z)\mapsto(y,P(y,z))$ by uniqueness. It [holds the inverse of the partial derivative fixed](../KSRefinement/FrozenGraph.lean) at the evaluation point when bounding higher derivatives. The coefficient of the highest derivative in the remaining product vanishes at that point. The [product estimate](../KSRefinement/BoundedApplication.lean) therefore needs bounds only on lower derivatives of the unknown. For the minimum, [the partial gradient](../KSRefinement/ParameterGradient.lean) gives the equation and the verified Hessian supplies its derivative in the slice variable.

[parameter_level_solution](../KSRefinement/ParameterLevel.lean) applies the same argument to a varying constraint chart. It uses the inverse row bound of two for the rectified constraint and local injectivity of the chart. The result allows a solution selected on a different domain provided it solves the equation and stays inside this chart. [solve_chart](../KSRefinement/CubeEquation.lean) verifies both properties on a fixed product ball for the actual periodic solver. [equation_bound and solve_bound](../KSRefinement/CubeSolve.lean) supply the joint estimate for that equation and then for its solution.

### Varying the constraint and the free energy

The independent variables are a bounded field of logarithms $X$ on the cover and a free slice coordinate $z$ on a cubic torus. At each free link the [absolute coordinate](../KSRefinement/ParameterLinks.lean) is the logarithm of the product of the rotation of $z$ with the reference link read from $X$. Each input projection has norm at most one.

On a ball independent of the period, the absolute field realizes exactly the same fine links. [joint_hard](../KSRefinement/ParameterHard.lean) expresses the constraint as the identity-background constraint in absolute coordinates followed by a link quotient. The radius accounts for the $16^k$ bound on grouped link deviations. This gives common bounds at every fixed derivative order. [joint_root and base_bound](../KSRefinement/ParameterSites.lean) give the same conclusion for a rooted polynomial in the free field and each entry of the constraint matrix at zero. The matrix estimate uses one additional derivative, in a direction with zero background component.

[EntryBound.inverse](../KSRefinement/EntryInverse.lean) controls each derivative of a matrix inverse from an entry bound for the original matrix and a bound on the inverse at the evaluation point. At every step the identity $D(M^{-1})=-M^{-1}(DM)M^{-1}$ costs two matrix products. Each contracted index contributes at most its cardinality. The resulting majorant remains subexponential at every fixed order.

For the constraint matrix $L$, [splitting_bounds](../KSRefinement/CubeSplitting.lean) uses the verified Gram gap and inverse row sums to bound the section $R=L^\top(LL^\top)^{-1}$ on a common ball. Both index sets grow at most cubically. [penalty_bound](../KSRefinement/CubeNormal.lean) then bounds the joint derivatives of the auxiliary normal energy $\|RLy\|_2^2/2$ on a ball around zero. No derivative estimate for the center is used.

### Classical output on cubic tori

[center_of_sites](../KSRefinement/CubeSites.lean) sums joint site bounds and adds the auxiliary normal energy. Each term is evaluated at the stationary point, with both arguments kept independent while differentiating. The number of fine sites is a cubic polynomial in the period for fixed grouping length.

[The first variation](../KSRefinement/CubeVariation.lean) evaluates a joint derivative on the vector with zero background component and slice component $x-x_0$. For either choice of center, common bounds on the planted sites and the normal term through order $n+2$ give bounds through $n+1$ for [the corrected classical output](../KSRefinement/CubeClassical.lean). [joint_classical](../KSRefinement/CubePlanted.lean) now supplies both sets of bounds. The proof estimates the constrained energy on a product ball before shrinking the background radius to place the stationary points inside it.

For every fixed grouping and every regular incoming interaction, **center_derivatives** and **classical_derivatives** in the same file give subexponential bounds on the cubic tori at every finite order. This settles the classical coefficient of the finite-period derivative estimate. The [Taylor array construction](#existence-of-the-one-step-taylor-arrays) and the [principal Gaussian identity](#the-principal-gaussian-block-identity) identify the tensors used by the physical trajectory.

### Parameter integrals on the background space

[OnFiber.bounded_near](../KSRefinement/IntervalJet.lean) bounds a continuous integrand near a fixed parameter uniformly over the compact integration interval. A finite cover of that interval supplies one neighborhood in the parameter space. The same argument applied to the first derivative gives a dominating constant for differentiation under the integral. This removes the previous compact-ball hypothesis on the parameter space and allows the bounded logarithm fields on the cover.

### Derivatives at zero Morse displacement

[centered_bound](../KSRefinement/EntryAverage.lean) estimates the averaged Hessian with moving center and independent displacement. [EntryBound.squareRoot](../KSRefinement/EntryRoot.lean) applies implicit differentiation to the equation $S^2=H$ using the positive branch and the existing Sylvester inverse bound. [EntryBound.logarithm](../KSRefinement/EntryLog.lean) controls an integral matrix logarithm from resolvent bounds along the pencil at a single point.

[CubeMorse](../KSRefinement/CubeMorse.lean) applies the average and square-root estimates to the actual stationary energy and differentiates the forward Morse map. [CubeBackward](../KSRefinement/CubeBackward.lean) treats the inverse as the selected local solution, using the verified injection radius and the inverse Jacobian rows. The cutoff equals the identity near zero. The results **argument_graph** and **free_graph** bound the incoming logarithms paired with the reconstructed slice and free fields, respectively. The estimates hold at zero Gaussian displacement while allowing derivatives in both variables.

### Mixed derivatives of the shell tilt

[CubeMorseLog](../KSRefinement/CubeMorseLog.lean) estimates the two diagonal logarithms of the forward Morse derivative. The second matrix is identified locally with the inverse positive square root times the Jacobian. [CubeHardLog](../KSRefinement/CubeHardLog.lean) does the same for the lifted constraint and the Gram determinant, including its distribution over coarse sites. [CubeTerm](../KSRefinement/CubeTerm.lean) adds the Haar logarithm and inherited rooted interaction.

[tilt_derivatives](../KSRefinement/CubeTilt.lean) bounds all mixed derivatives of the resulting physical tilt at zero Gaussian displacement on a common ball in the incoming logarithms. Here the polynomial volume loss from summing over sites is allowed. The same file treats the uncontracted site contributions separately.

### All six finite-period estimates

[One contraction](../KSRefinement/ParameterContraction.lean) uses at most three extra derivative orders. This includes a spare order for differentiation under the radial integral. [ParameterWords](../KSRefinement/ParameterWords.lean) iterates the bound. A word of length $l$ on $d$ free coordinates has $(6d)^l$ possible choices of pair locations and attached vertices in the five-level expansion. The cutoff at four pairs means that a bound through order $n+12$ on the tilt suffices for order $n$ on the [rooted fluctuation sum](../KSRefinement/ParameterSource.lean).

For a regular interaction and a fixed grouping, [periodic_derivatives](../KSRefinement/PeriodicDerivatives.lean) proves **PeriodicBounds** at every finite order for the stationary assignment, with the radius and majorant uniform in the incoming ratio. In particular, order 14 supplies the cover estimate **background_estimate** for an adequate chart. This includes all six coefficients.

[stationary_iff](../KSRefinement/PeriodicDerivatives.lean) reduces the remaining identification precisely to **PeriodicIdentities**. For the short group this tests the first incoming ratio. For the full group it tests every incoming ratio. [periodic_trace](../KSRefinement/PeriodicTrace.lean) takes these tensor limits as the coefficient hypothesis, retaining the microscopic input, the regular color-invariant interaction, sufficient grouping and successful histories.

### Existence of the one-step Taylor arrays

For a regular incoming interaction, fixed grouping and adequate chart, [stationary_output](../KSRefinement/ExtractedColor.lean) constructs arrays for all retained degrees and all incoming ratios. The arrays are symmetric, vanish on every tuple meeting the axial tree and inherit constant color invariance. Their values on all finitely supported independent logarithm fields equal the limiting radial Taylor coefficients. The normalized finite-period tests converge to these values.

The proof uses [finite support](../KSRefinement/PeriodicSupport.lean) of the cubic derivatives. If the farthest coordinate in a tuple has radius $R>0$, the cube of side $R$ does not read that coordinate. The entire derivative on this tuple is therefore bounded by the error in passage to the limit, at most $C e^{-\alpha R}$ with $\alpha>0$ uniform in the ratio. A separate bound handles the origin.

[ProbeDecay.mass](../KSRefinement/ProbeArray.lean) gives an explicit norm bound at every weight $0<\nu<\alpha$. At order $p$ use $\delta=(\alpha-\nu)/(p+1)$ and sum one factor $e^{-\delta r}$ per argument. This costs at most $C(3\,\mathrm{volume}(\delta))^p$. [Finite expansion](../KSRefinement/ProbeEvaluation.lean) in the projected coordinate basis and [symmetrization](../KSRefinement/ExtractedJets.lean) recover the diagonal. For color invariance, the cutoffs commute with conjugation and the density tail tends to zero.

The output weight can be smaller than the input weight. This result alone does not supply a weight valid after arbitrarily many steps or identify the arrays with a prescribed trajectory.

### Changing weights and realizing a trajectory

[Canonical.same](../KSRefinement/CanonicalArray.lean) proves uniqueness from the local tests. The polarization argument works inside the linear subspace of finite fields vanishing on the tree. Its point probes read every remaining entry. At different weights the unweighted entries agree. [Lowering the weight](../KSRefinement/ChangeWeight.lean) contracts the norm, preserves the nonlinear density and [commutes with the Gaussian diagonal](../KSRefinement/WeightDiagonal.lean).

[orbit_iff](../KSRefinement/RatioOrbit.lean) characterizes the families $X_r$ that can be realized as the arrays of a regular interaction. Besides the prescribed Gaussian entry, one needs uniform boundedness at each degree and the estimate

$$
\|X_{i+kn,d}-X_{j+kn,d}\|\le C_d (s^{-1/8})^n,\qquad s=2^k.
$$

For the reverse implication, take the first $k$ arrays as seed values. At each other degree the source at $r$ is $X_{r+k,d}-D_{r,d}X_{r,d}$, independent of the extra argument of earlier entries. The existing transport and comparison estimates prove regularity. Induction then recovers $X$ at every ratio. This is a realization of a prescribed family. The [finite-period comparison](#all-six-outputs-with-a-common-weight) and the [construction of the trajectory](#constructing-the-trajectory-from-two-local-laws) verify the additional requirements in the physical application.

[AxialOrbit.change](../KSRefinement/WeightOrbit.lean) applies the construction after decreasing the weight of the entire family. It retains color invariance and canonical arrays. The same file supplies the Gaussian starting orbit with these properties.

### A margin in the comparison exponent

[RatioReserve](../KSRefinement/RatioReserve.lean) proves comparison at any exponent $0<p<1/4$ for the Gaussian coefficient and the one-step Gaussian lift, provided $\mu<\mathrm{exponent}(c)(1-4p)$. Reducing the spatial weight can always achieve this. [RatioTransport](../KSRefinement/RatioTransport.lean) passes the estimate to the diagonal operators on each tensor order.

For a non-Gaussian degree, [Schedule.solve](../KSRefinement/RatioSolution.lean) constructs the unique solution of $x_{r+k}=D_r x_r+F_r$ with any prescribed values at $0\le r<k$. If the source has comparison exponent $p$ then **MeshRate.solution** proves the same exponent for the solution. Uniform boundedness follows first from the product estimate. The difference equation then has two forcing terms, the source difference and the diagonal difference applied to a bounded trajectory. The solution respects canonical normalization and commutes with lowering the spatial weight. Thus the linear recurrence costs no comparison exponent, regardless of depth. The sections below prove comparison of the one-step nonlinear output on a prescribed incoming family.

### Passing a cutoff estimate through extraction

[PeriodicRate](../KSRefinement/PeriodicRate.lean) asks only for a bound on the difference of two finite-torus derivatives at zero. At common depth $n$ and cube side $i+1$, allow cost $u(i)(s^{-p})^n$ for any subexponential $u$. [Subexponential.choose_period](../KSRefinement/MeshInterpolation.lean) uses $i$ equal to a sufficiently large fixed integer times $n$. The cover approximation error and the amplified cost are then bounded by a constant times $(s^{-q})^n$ for any $0<q<p$.

[CoverControl.extracted_rate](../KSRefinement/ExtractedRate.lean) proves this conclusion for the weighted array norm at any sufficiently small positive weight. It combines the estimate on the derivative with exponential decay in the farthest argument before summing the entries. The result is conditional on the finite-period comparison at the chosen degree.

### Finite-period values suffice

[higher_rate](../KSRefinement/HighInterpolation.lean) controls any fixed derivative order at any strictly smaller exponent, using sufficiently many bounded derivatives on a ball. The order needed is independent of the ball radius, the dimension and the period. For the first derivative, $n+1$ bounded derivatives retain the fraction $n/(n+2)$ of the value exponent. Applying the previous estimate to the function and then to its first derivative gives a second derivative bound at the square of the previous fraction. Balancing this against the value on a short line gives the next fraction.

[cubic_comparison](../KSRefinement/CubicComparison.lean) allows the normed space to vary with the period. [stationary_rate](../KSRefinement/StationaryRate.lean) combines this with the high derivative estimates already proved for the actual stationary assignment. It suffices to bound the change of the **values** of the coefficient on a common small ball in the background. The cost may grow subexponentially in the side of the torus. This comparison between different incoming ratios is distinct from comparing two periods at the same incoming ratio.

### The two incoming classical energies

[RatioEnergy](../KSRefinement/RatioEnergy.lean) assumes comparison of the incoming coefficients at exponent $p$. Factoring out $(s^{-p})^n$ leaves an array with bounded norm. Linearity of the density and the joint site estimate control all fixed derivatives of the resulting difference. On summing over sites, the auxiliary penalty cancels exactly.

[center_comparison](../KSRefinement/RatioCenter.lean) estimates the distance between the actual stationary points on the same cubic torus and with the same background. The gradient of the first energy at the second center equals the difference of gradients there. The verified inverse Morse estimates convert it to a displacement bound at the original comparison exponent. The constants may grow subexponentially in the side length. [RatioShift](../KSRefinement/RatioShift.lean) then compares the planted energy of each site evaluated at the two centers. [RatioSlope](../KSRefinement/RatioSlope.lean) compares the reference first variations on different directions. In [classical_rate](../KSRefinement/RatioClassical.lean) the directions are the two center differences used in the stationary correction. Their change is controlled by the comparison for the physical centers and for the quadratic reference centers. Summing over children proves the value estimate for the corrected classical coefficient at exponent $p$. **classical_array_rate** gives the result for each classical array at every $0<q<p$ and sufficiently small positive weight. These results assume a regular incoming interaction with comparison exponent $p$ and a spatial weight satisfying **Allows**.

### Moving the integration coordinates

[RatioHessian](../KSRefinement/RatioHessian.lean) bounds the change in the Hessian at a common displacement from the two centers. The estimate uses the third derivative of one energy to account for the distance between the centers. [RatioAverage](../KSRefinement/RatioAverage.lean) integrates it along both segments and specializes the transport estimates to identity matrices. [RatioForward](../KSRefinement/RatioForward.lean) applies the mixed Sylvester equation to the positive roots. Finally [RatioBackward](../KSRefinement/RatioBackward.lean) compares the inverse images of a common Morse coordinate, the arguments of the constraint, and the reconstructed free fields. All these steps preserve the comparison exponent $p$ on a uniform small ball in the background and Morse variables. They require regularity and incoming comparison for the interaction.

### Comparing the logarithm of the density

[RatioJacobian](../KSRefinement/RatioJacobian.lean) interpolates one component of the forward map at a time. [RatioLog](../KSRefinement/RatioLog.lean) bounds the change in each diagonal entry of both matrix logarithms at common displacement. The comparison uses the exact factorization of the forward Jacobian and the resolvent bounds for the two matrix pencils. [RatioAxis](../KSRefinement/RatioAxis.lean) moves the displacement and includes the logarithm from the hard constraint. [RatioTerm](../KSRefinement/RatioTerm.lean) controls the Haar factor and the inherited interaction.

For any $0<q<p$, [RatioTilt](../KSRefinement/RatioTilt.lean) proves a bound at exponent $q$ for the uncontracted value and any fixed number of displacement derivatives of the difference of the two tilts at zero. It uses a regular interaction with comparison at $p$ and the adequacy of the chart radii. A first interpolation controls the Jacobian at an exponent strictly between $q$ and $p$. A second interpolation controls the derivatives of the tilt. The Gram contribution cancels before summation.

### All six outputs with a common weight

[RatioPairs](../KSRefinement/RatioPairs.lean) compares two contraction sums by putting the tilts at the ends of an affine segment of length $\delta=(s^{-q})^n$. Division of the tilt difference by $\delta$ gives bounded derivatives through order 13. The parameter estimate for the connected formula then bounds its first derivative along the segment. The mean value estimate recovers the full factor $\delta$.

[RatioPositive](../KSRefinement/RatioPositive.lean) combines the contraction sums with the origin values. [charts_compared](../KSRefinement/RatioOutput.lean) now gives simultaneous output arrays for all six orders and all grouping lengths up to the chosen maximum. For a regular interaction satisfying **ComparedAt** and **Allows** at $p$, these canonical arrays satisfy **MeshRate** at every $0<q<p$ for all sufficiently small positive weights, with a threshold depending on $q$. They represent the derivatives of the stationary assignment on local fields, satisfy the normalized periodic tests, and inherit color invariance at each incoming ratio.

This proves a one-step estimate for an entire given family of inputs. It does not assert that the output is the next member of that family.

### Constructing the trajectory from two local laws

[InitialJets.construct](../KSRefinement/OrbitConstruction.lean) is a **conditional** construction. It takes a canonical color-invariant microscopic array with the prescribed principal Gaussian coefficient and two hypotheses from [OrbitResponse](../KSRefinement/OrbitResponse.lean).

* **GaussianLaw** identifies the degree $(0,2)$ of a stationary output with the prescribed Gaussian at the next ratio.
* **ResponseLaw** compares the stationary Taylor coefficients of two regular interactions on local test fields. Assume their earlier entries at the incoming ratio agree after removing the exponential weights. On a full step a change $y$ in the current non-Gaussian entry must change the output at that degree by $D_m y$. For short steps only $y=0$ is needed. The formula permits lowering the spatial weight.

The [initial family](../KSRefinement/OrbitStage.lean) uses the entire seed at ratio zero and Gaussian entries alone at positive ratios. In lexicographic order on the retained loop orders and tensor degrees, [OrbitCorrection](../KSRefinement/OrbitCorrection.lean) solves for a correction $y$ with $y_0=0$. The initial values for the other residues come from the short groups. The full-group source is the output of the current family, whose entry at this degree is zero at positive ratios. [OrbitUpdate](../KSRefinement/OrbitUpdate.lean) adds the correction and proves regularity independently of the response identity.

Under **ResponseLaw** the update keeps the previous matches and fills the new one. [OrbitColor](../KSRefinement/OrbitColor.lean) recovers color symmetry by induction on the ratio using uniqueness on local tests. [OrbitInduction](../KSRefinement/OrbitInduction.lean) starts with exponent $3/16$ after reducing the weight as necessary. Each update chooses an intermediate exponent strictly above $1/8$. Only finitely many updates occur. The end result has positive spatial weight, unchanged microscopic tensors, regularity and color invariance. With **GaussianLaw** it satisfies every required periodic identity.

### The tangent of the physical minimum

[LinearEquilibrium](../KSRefinement/LinearEquilibrium.lean) applies the patch comparison to a globally small background. With the same field on both sides, the matching radius may be arbitrarily large. [minimum_derivative](../KSRefinement/TangentMinimum.lean) identifies the derivative of the minimizing field in absolute logarithms at zero as the three-color Gaussian lift of the sampled direction on the torus.

[TangentTree](../KSRefinement/TangentTree.lean) divides each tree coordinate by the square of one plus the radius. This gives a uniform quadratic remainder in the sup norm and a continuous linear derivative to the space of weighted coordinates. Restoring those factors inside the multilinear form recovers the exact density. [TangentDensity](../KSRefinement/TangentDensity.lean) and [MinimumDensity](../KSRefinement/MinimumDensity.lean) show that the leading coefficient of a degree-$n$ density on the minimizing field is its value on this linearized tree field. All rescaled limits at lower degrees vanish. [RayLeading](../KSRefinement/RayLeading.lean) recovers normalized Taylor coefficients from such limits.

### Sensitivity of the stationary point

[LineGrowth](../KSRefinement/LineGrowth.lean) proves a local interpolation estimate in a real normed space. If a smooth scalar function is $O(\|p\|^{n+1})$ at zero and has bounded derivatives through $n+1$ nearby, its gradient is $O(\|p\|^n)$. The proof rescales each direction to the unit interval, finds points of small intermediate derivatives by repeated mean value estimates, and propagates from those points using the highest derivative bound. [LocalOrder](../KSRefinement/LocalOrder.lean) also controls the remainder after subtracting a moving first variation.

[CubeGerm](../KSRefinement/CubeGerm.lean) proves that the selected solutions of the hard equation for two charts agree near zero. In joint logarithm and slice coordinates the weighted logarithms of the planted field are first order. If the unweighted classical tensors of two interactions agree below degree $n+1$, [ClassicalOrder](../KSRefinement/ClassicalOrder.lean) bounds their joint gradient difference by $O(\|p\|^n)$. At the second center its vertical component gives the gradient of the first energy. The Morse estimate in [CenterOrder](../KSRefinement/CenterOrder.lean) then bounds the difference of centers by $O(\|X\|^n)$ in the background logarithms $X$. In particular the displacement from the quadratic reference is second order. These local constants may depend on the cubic period.

### Classical response on finite periodic cubes

The two quadratic reference charts on either side of a change in weight have the same classical energy near zero. [StationaryGerm](../KSRefinement/StationaryGerm.lean) proves equality of their centers and slopes there. [StationaryOrder](../KSRefinement/StationaryOrder.lean) proves cancellation separately at each fine site. For degree $r$ at least three, the displacement between the actual two centers is of order $r-1$. The linear term left after subtracting the reference slope has a second-order coefficient. The quadratic Taylor remainder is of order $2(r-1)$. Both errors therefore vanish through degree $r$. At the principal degree the correction itself is third order.

[LayerResponse](../KSRefinement/LayerResponse.lean) determines the direct response of a changed layer on the old minimizing field. [ClassicalRay](../KSRefinement/ClassicalRay.lean) and [TangentBlock](../KSRefinement/TangentBlock.lean) combine the two arguments. For every cubic period, `gaussian_test` computes the principal coefficient and `classical_test` computes the difference at every other classical degree. They equal the sum of the appropriate tangent densities on the Gaussian lift over the fine children of the root, including the scale factor. The normalized periodic tests converge to the stationary output by `cube_test_limit`.

### Positive loops and the two linear limits

The [Haar normalization](../KSRefinement/HaarNormalization.lean) is independent of the local link box. On their common patch the two boxes give the same parameterized mass, which is finite and strictly positive. [MorseGerm](../KSRefinement/MorseGerm.lean) shows that agreeing energies near the common center have the same Morse map and determinant near zero displacement. [SliceGerm](../KSRefinement/SliceGerm.lean) proves that the inverse substitutions also agree even when their trimming radii differ.

For a change at positive loop order, the entire classical layer is unchanged. [FluctuationGerm](../KSRefinement/FluctuationGerm.lean) identifies both the assigned Jacobian and the earlier tilted functions near zero. Equality of their gradients gives equality of each first-pair fluctuation contribution. The remaining inherited term has the direct response computed in [LayerResponse](../KSRefinement/LayerResponse.lean).

[CubeResponse](../KSRefinement/CubeResponse.lean) thus proves the finite-period response at **every retained degree**, including changes of weight. [TangentLaws](../KSRefinement/TangentLaws.lean) reduces the two inputs of the trajectory construction to two limits involving only linear Gaussian lifts. The first is the principal quadratic block sum at the next ratio. The second is the sum of an arbitrary changed tensor on the children, with prefactor $s^{1-\ell}$, compared to its prescribed diagonal transport. Neither limit requires a nonlinear interaction as input.

### The diagonal response on the cover

[PeriodicProbe](../KSRefinement/PeriodicProbe.lean) proves that signed periodic representatives eventually agree with every fixed tuple of input coordinates. Their sup norm never increases. The absolutely summable coefficient majorant gives convergence for each whole form. [BlockChildren](../KSRefinement/BlockChildren.lean) decomposes the origin block into its half-open child offsets, even at coarse period one.

[ChildEvaluation](../KSRefinement/ChildEvaluation.lean) rewrites each tangent density as an evaluation of the corresponding lifted coefficient on the periodic probe. The curl of the restored angular field agrees with the original curl, so both give the same tree coordinates. This proof retains all columns at finite period and removes the tree columns on the limiting independent test field. In fact signed periodization preserves independence because it preserves zero coordinates. [GaussianProbe](../KSRefinement/GaussianProbe.lean) uses this property and expands the principal quadratic form as the sum of the assigned energies of the three scalar channels.

[TransportTangent](../KSRefinement/TransportTangent.lean) proves the resulting limit for every retained degree, every incoming ratio and every independent bounded field. It is exactly the given diagonal transport. In particular **`Block.physical_response` proves `ResponseLaw` without an additional hypothesis**.

### The principal Gaussian block identity

[SignalNesting](../KSRefinement/SignalNesting.lean) proves that the fine signal at ratio $Ms$ is $s^2$ times the signal at ratio $M$ on the angular lift, evaluated on the same finest grid. The half-open children partition the coarse cell. Summing their assigned energies therefore gives the next assigned energy, with the required scaling.

[GaussianStep](../KSRefinement/GaussianStep.lean) applies this identity to each of the three colors. **`ShellChart.quadratic_block` holds at every finite cubic period**, including period one. Passing to the cover proves `Block.physical_gaussian`. Both local laws are now theorems. Given canonical color-invariant input jets with prescribed principal quadratic tensor, **`Block.InitialJets.build_orbit` constructs a regular matched interaction at a positive spatial weight**. Its input tensors agree with the original tensors after removal of the respective weights. The construction includes every preliminary group and every full step at every incoming ratio.

## Physical input

[Path.initial_orbit](../KSRefinement/TrackQuadratic.lean) constructs compatible jets with the required microscopic error. The [initial tensor calculation](Microscopic.md#identifying-the-initial-tensors) uses the same periodic probes and Maxwell signals as the Gaussian block identity. [Trajectory.rules](../KSRefinement/PhysicalTrajectory.lean) now supplies the physical matching conditions throughout the multiscale argument.
