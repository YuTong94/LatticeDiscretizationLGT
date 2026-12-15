# Gaussian interpolation and the diagonal Taylor operator

The formulas below use the output spacing as length unit, as in §§3 and 4 of the [revised paper](../paper/KS_spatial_refinement.pdf). Names are relative to the namespace `KS`. The first question concerns the constrained quadratic problem. The second concerns the nonlinear Taylor recursion. The latter uses the [local interaction bounds](LoopCoefficients.md) and [one-step integral estimates](Uniformity.md) proved separately for the physical construction.

## Differential of the SU(2) block map

For curves of unit quaternions based at identity, [normalization](../KSRefinement/QuaternionJet.lean) leaves the weighted derivative unchanged because all tangent vectors have zero radial component. In the [raw block rule](../KSRefinement/BinaryVariation.lean) the connectors contribute the difference of two vertex terms. The adjusted frames cancel those terms in the centered rule. [The vertex variation](../KSRefinement/FrameVariation.lean) of a gauge transformation is its tent average.

[The 27 weights](../KSRefinement/TentWeights.lean) agree with the law of the difference of two independent binary offsets. [`Binary.linear_group`](../KSRefinement/BinaryAverage.lean) identifies the derivative for a composition of $k$ steps. [`Binary.Varies.log_rate`](../KSRefinement/ExponentialLinks.lean) gives the derivative in the actual logarithmic coordinates, divided by $2^k$. This is exactly [`Block.block`](../KSRefinement/LinearBlock.lean) at ratio $2^k$.

The estimate also holds at finite amplitude. Let $U_e=\exp(sA_e)$ with skew-adjoint quaternions $A_e$. Suppose $s>0$, $sM$ lies in the logarithm chart, and $\|A_e\|\le M$ on the input sites within distance $3(2^k-1)$ of the selected anchor. For each color component, [`Binary.physical`](../KSRefinement/ExponentialLinks.lean) bounds the discrepancy between the output logarithm divided by $2^k s$ and the linear average by

$$
\frac{8 C_{\log} 28^{2k}}{2^k} s M^2.
$$

The [normalization error](../KSRefinement/AverageRemainder.lean) and the [one-step word estimate](../KSRefinement/BinaryRemainder.lean) are quadratic. The [iteration](../KSRefinement/GroupedRemainder.lean) is local on the covering lattice. The prefactor is uniform in the volume at fixed $k$. It grows with $k$ and is insufficient on its own for arbitrarily many successive groups. The derivative at general curved backgrounds and the nonlinear constrained integral require additional estimates.

## Tree coordinates for the hard constraint

Fix $s=2^k$. The [cube gauge](../KSRefinement/CubeGauge.lean) transports each vertex from the corner of its own half-open cube along the ordered coordinate path. The transporter is the identity on every anchor. Consequently the raw $k$-step endpoint stays exactly the same after gauge fixing. The reference lift of $B$ uses $B$ on outgoing faces of cubes and the identity on internal edges. Its only possibly nontrivial plaquettes cross two faces, where they agree with a coarse plaquette.

[Comparison to straight transports](../KSRefinement/AnchorBlock.lean) gives a curvature bound $640^k\delta$ for the blocked field. At fixed $k$ the [defect of reblocking the reference](../KSRefinement/ReferenceBlock.lean) and the [distance of a tree-fixed field from its reference](../KSRefinement/CubeDeviation.lean) are bounded linearly in the corresponding plaquette bound, uniformly in the volume. Flat coarse fields reblock exactly.

[`Cube.domain`](../KSRefinement/HardConstraint.lean) chooses a radius $r>0$ and threshold $\eta>0$ before the fields. Every fine field with plaquette distances at most $\eta$ has [coordinates](../KSRefinement/CubeChart.lean) of sup norm below $r$ relative to its own endpoint. They vanish on tree edges and reconstruct its fixed representative uniquely in this box. For every background with curvature at most $640^k\eta$, the logarithmic equation on the box is [equivalent to the group equation](../KSRefinement/ConstraintBox.lean). This is an entrance and uniqueness result for the coordinates of a given representative. The [coarea argument](Uniformity.md#coarea-in-logarithmic-coordinates) supplies the parameterization and density on the regular fiber.

### Periodic fields and the Haar integral

On a torus with periods divisible by $s$, [the cube gauge descends](../KSRefinement/TreeGrid.lean) to an actual spacetime gauge transformation. The [retained fields](../KSRefinement/PeriodicDomain.lean) at all sufficiently fine levels have unique [coordinates on the free bonds](../KSRefinement/FreeCoordinates.lean) in the box. The lower bound on the side depends on the grouping and the upper cutoff coefficient. This result uses the endpoint and the open plaquette support of the stopped laws.

The frame [uses only the tree bonds](../KSRefinement/CubeTree.lean). Given these bonds, the change of all other links consists of left and right translations. [Haar invariance and the product law](../KSRefinement/HaarSplit.lean) give [independent normalized Haar variables](../KSRefinement/TreeHaar.lean) on the remaining bonds. [Restoration](../KSRefinement/RestoreTree.lean) keeps the original tree values and undoes those translations. For the true interacting weight, [`Model.tree_split`](../KSRefinement/PhysicalTree.lean) proves that sampling the fixed representative with its exact slab density and restoring an independent product Haar tree gives back the physical law.

For *any* trial jets, [`Cube.trial_forward`](../KSRefinement/TreeIntegral.lean) expresses the stopped pushforward using the free links and the tree average of the input weight. For a gauge invariant weight the average reduces to evaluation on the representative. This computation removes the tree variables. The [Haar factor](Uniformity.md#the-haar-factor) enters when the endpoint is fixed in this remaining integral.

## A finite right inverse at identity

Use angular units in one real color component. The [flat raw rule](../KSRefinement/FlatRule.lean) is $L=P-\nabla W$, where $P$ sums two successive links and takes the tent average and $W$ averages the ordered path integrals from each anchor. It sends a gradient to the gradient of the restriction to anchors.

The [dyadic lift](../KSRefinement/CompactLift.lean) $J$ vanishes off the lines with even transverse coordinates. On a retained line with coarse values $a_j$ its two values in cell $j$ are

$$
x_j=3a_j-a_{j-1},\qquad y_j=3a_j-a_{j+1}.
$$

Only [three offsets survive](../KSRefinement/CompactIdentity.lean), giving
$16(PJa)_j=y_{j-1}+3x_j+3y_j+x_{j+1}=16a_j$.
Adding the gradient of $WJa$ extended constantly within each cell now gives a right inverse for $L$. [Iterating and fixing the cube trees](../KSRefinement/FlatTrees.lean) gives a right inverse for $k$ raw steps. Each output uses a finite linear combination of input entries, with the same [translation law](../KSRefinement/FlatCovariance.lean) in each cube.

For a second identity, subtract from the tree-fixed field the reference lift of its linear endpoint. The discrepancy kills every gradient. Subtracting the gradient of an ordered path potential therefore leaves the discrepancy unchanged and [expresses it through finite strips of plaquettes](../KSRefinement/FlatFilling.lean). In particular, [`Flat.zero_block`](../KSRefinement/FlatKernel.lean) recovers each tree-fixed zero-block variation from its curl by a finite linear functional of the curl translated to its anchor. [`Stencil.Form.energy`](../KSRefinement/FiniteStencil.lean) bounds a finite linear functional over a family of inputs of arbitrary size.

## The quadratic problem on a Fourier fiber

[The actual spaces and symbols](../KSRefinement/FiberMaps.lean) include all $N^3$ fine aliases, the three directions of every link and the coarse momentum $\theta\in[-\pi,\pi]^3$. The positive integer $N$ is the ratio of spacings. The aliases $m_i=0,\ldots,N-1$ give the phases at $(\theta_i+2\pi m_i)/N$. The real norm on each array is its complex Euclidean norm. Origin aliases and harmonic components are included, also for $N=1$.

* [Fiber.G1](../KSRefinement/FiberProjection.lean) proves the bound on the sum of the squared link norm and squared physical gradient norm. It uses the explicit orthogonal projection $P=I-M^*(MM^*)^{-1}M$. [Fiber.estimate](../KSRefinement/FiberCoercivity.lean) instantiates the abstract proof in [Gaussian.lean](../KSRefinement/Gaussian.lean) with the [tent symbols](../KSRefinement/Tent.lean). [Fiber.G1_sum](../KSRefinement/FiberProjection.lean) sums the result over arbitrary finite sets of fibers.
* The [two moments of the pinned equation](../KSRefinement/PinnedOscillator.lean) and [summation of the endpoint energies](../KSRefinement/EndpointPower.lean) in §3 give the actual face weights at all frequencies. [The physical Taylor coefficient](../KSRefinement/TrackQuadratic.lean) is computed from the first variations of the short solution. An additional [oscillator calculation](../KSRefinement/SlabModes.lean) in the library checks the expression from the archived §3.
* [Slab.G2](../KSRefinement/SlabHessian.lean) gives existence and uniqueness of the inverse and a uniform bound on the $H^2$ norm of the field and the Euclidean norm of the multiplier. Its only parameter restrictions are $c>0$, $N>0$, and the real momentum box. The constant depends on $c$.

For a time phase $p$, spatial lattice eigenvalue $r\in[0,8]$, and aspect ratio $c$, put $u=1-\operatorname{Re}p$ and $S_j(x)=\sum_{n\ge0}x^n/(2n+j)!$. The [oscillator calculation](../KSRefinement/OscillatorForm.lean) yields electric weight $1/c$ and magnetic weight

$$
 2c\,\frac{S_2(c^2r)-uS_3(c^2r)}{S_1(c^2r)}.
$$

[OscillatorSeries.lean](../KSRefinement/OscillatorSeries.lean) proves $S_2-2S_3\ge1/6$ on nonnegative arguments by termwise comparison. Thus the second weight is in $[c/(3S_1(8c^2)),2c]$. The zero-frequency value requires no division by the frequency.

The [saddle estimate](../KSRefinement/SaddleTest.lean) uses a principal-mode right inverse $R$ of $L$. Test the first equation with $x+\delta Rz$, where $z$ is the multiplier. Positivity on this test field absorbs the cross term for a single choice of $\delta$ at all meshes. [TentMoment.lean](../KSRefinement/TentMoment.lean) and [AliasBlock.lean](../KSRefinement/AliasBlock.lean) give the [upgrade to two derivatives](../KSRefinement/SaddleRegularity.lean).

For a homogeneous first equation, [Quadratic.projected_zero](../KSRefinement/SaddleInverse.lean) uses the test gradient of $P d^*x$ itself. The constraint commutes with the gradient, so the multiplier drops out. The test gives $dP d^*x=0$. Orthogonality then gives $P d^*x=0$. [FiberMinimum.lean](../KSRefinement/FiberMinimum.lean) proves constrained minimality, equality of the curl for any two minimizers, and uniqueness in this gauge.

[Quadratic.effective](../KSRefinement/CoarseCurl.lean) compares the minimum with the squared coarse curl. The face average multiplies the tent by the two longitudinal box factors. This is a contraction. On the principal mode its absolute value is at least $2^{-8}$. Using the principal-mode lift as a competitor proves the upper bound with factor $256^2$, even in the harmonic sector.

## Localization, composition and cutoff comparison

[Slab.G3](../KSRefinement/SlabEstimate.lean) gives the half-Hölder estimate used in the cutoff comparison. [Slab.G3_exponent](../KSRefinement/SlabExponent.lean) gives the field, physical derivatives and the gradient Hölder estimate on the whole cover for **every** $0<\gamma<1$. The input can be any bounded real field, including any periodic field. The estimate uses the exponentially weighted sum of its absolute values around the cell of the evaluation point.

The proof first continues the [saddle operator](../KSRefinement/ContinuedSystem.lean) to complex coarse momenta, using opposite phases in the two slots of the continued curl. [StripInverse.lean](../KSRefinement/StripInverse.lean) controls the inverse on a strip independent of the mesh. The [per-alias bound](../KSRefinement/StripSummation.lean) contains a product of three squared reciprocal factors. For the full range of exponents, [Fiber.sum_moment](../KSRefinement/AliasExponent.lean) dominates the sum by a product of three series with terms $(1+n)^{-2+\gamma}$, including both ends of the alias interval. [Strip.slope_fractional](../KSRefinement/StripExponent.lean) bounds the difference of plane waves by using the size bound at high frequencies and telescoping at low frequencies. The same strip works for all $\gamma$ in the open interval. The series constant need not stay bounded as $\gamma$ tends to one. [ContourDecay.lean](../KSRefinement/ContourDecay.lean) moves the integral in the direction of maximal displacement. Fourier inversion on the three circles then gives the [response to plane waves](../KSRefinement/PlaneAction.lean), the [gauge identity](../KSRefinement/SlabGauge.lean) and [reproduction of constants](../KSRefinement/ConstantMode.lean).

[Block.G4](../KSRefinement/InducedComposition.lean) proves exact composition of the averaged angular kernels. In [GroupEquations.lean](../KSRefinement/GroupEquations.lean) the fine equations split into the equations for the separate intermediate aliases. Each solution is uniquely determined by its own intermediate average. This gives composition on the cover by absolutely convergent sums. [BlockLocalization.lean](../KSRefinement/BlockLocalization.lean) controls derivatives by averaging along the microscopic walk.

[Slab.G3_cell and Block.G3_cell](../KSRefinement/GaussianCell.lean) give the bounds with the mass taken at a single prescribed center for the entire enlarged cell. The input is any bounded field. The price of $D$ neighboring layers is a factor $e^{D\alpha}$ in the constant. Pairs more than a unit apart are covered by the size bound on the two gradients. [Block.G4_field](../KSRefinement/GaussianFieldComposition.lean) then proves the identity directly as equality of operators on such inputs. The proof sums absolute values over both the final and the intermediate coordinates before interchanging the two series.

The revised (G5r) is the [face weight comparison](../KSRefinement/WilsonWeight.lean) used in [the doubled grid estimate](../KSRefinement/DyadicSymbol.lean). The library also proves the archived first variation [Slab.G5](../KSRefinement/WilsonVariation.lean). [Dyadic.G6](../KSRefinement/DyadicEstimate.lean) proves

$$
  \|T_{1/N,1}v - I T_{1/(2N),1}v\|_{H^1_{1/N}}
       \le C(c)N^{-1}\|v\|.
$$

Here restriction sums the eight fine aliases of each coarse mode. The proof first uses a tent average so the difference satisfies the coarse constraint exactly. [DyadicGauge.lean](../KSRefinement/DyadicGauge.lean) controls the gauge error and the replacement of the average by restriction. For the [Euler equation](../KSRefinement/DyadicResidual.lean) the vertex factor controls the extra fine derivative even at frequencies where the coarse difference is zero.

[DyadicCount.lean](../KSRefinement/DyadicCount.lean) counts at most $(4\sqrt N)^3$ modes below the cutoff $\sqrt N$. Cauchy–Schwarz gives $O(N^{-1/4})$ on this set. The half-derivative moment gives the same bound on its complement. [DyadicKernel.lean](../KSRefinement/DyadicKernel.lean) transfers the bound for fields and first differences to each pair of sites. [Block.derivative_comparison](../KSRefinement/BlockCutoffs.lean) gives the difference of the induced physical derivatives at microscopic counts $2^k s^m,2^l s^m$ bounded by $C(c,p)s^{-pm}\exp[-(1-4p)\alpha d]$ for every $0<p<1/4$. Both preliminary exponents are arbitrary. The derivative comparison uses any fixed output ratio at least two, with the same constant for all such ratios.

## From a scalar lift to all diagonal products

[Cover.GaussianLifts](../KSRefinement/GaussianLifts.lean) specifies untranslated scalar kernels on $\mathbb Z^3$. Its fields include the first-difference estimate in angle units, exact scalar composition, covariance under coarse translations, preservation of point-source gradients and bounded columns for one step. [Block.lifts](../KSRefinement/SlabHierarchy.lean) supplies these data for every positive preliminary factor. [Block.compared](../KSRefinement/BlockCutoffs.lean) supplies the two-cutoff comparison for the dyadic families at exponent $1/8$.

1. [Cover.circulation_mass](../KSRefinement/CoverDecay.lean) proves (1). [Cover.tree_bound](../KSRefinement/CoverDecay.lean) proves the weighted and unweighted forms of (16). The [coordinate tree](../KSRefinement/TreeCoordinates.lean) needs only two signed strips and at most $2D$ plaquettes for a link based at distance $D$.
2. [Cover.tree_compose](../KSRefinement/TreeSum.lean) cancels the intermediate gradients. Absolute convergence permits regrouping the endpoints by vertex for potentials growing linearly. [Cover.curvature](../KSRefinement/CurlEstimate.lean) gives the $n^{-2}$ curl estimate for bounded inputs including periodic lifts with flat holonomy. [ChildPaths.lean](../KSRefinement/ChildPaths.lean) and [ShiftedRows.lean](../KSRefinement/ShiftedRows.lean) keep track of the changing origins. [ColorRows.lean](../KSRefinement/ColorRows.lean) carries the three colors without a loss at each scale.
3. Coefficients store $e^{\mu D}F$ in a real $\ell^1$ space over ordered lists of links. [TensorRows.lean](../KSRefinement/TensorRows.lean) applies the maximum-radius penalty to one leg at a time. [TensorCompose.lean](../KSRefinement/TensorCompose.lean) proves exact cancellation of the intermediate weights. [DiagonalProduct.lean](../KSRefinement/DiagonalProduct.lean) composes along each descendant path before taking a norm. The resulting bound in (17) is $C_k n^{4-\ell-2k}$ with one prefactor for the whole product.
4. [RootedJets.lean](../KSRefinement/RootedJets.lean) derives the diagonal comparison by replacing one leg at a time. The [construction of the trajectory](LoopCoefficients.md#constructing-the-trajectory-from-two-local-laws) uses the Gaussian bounds, initial data and triangular dependence. The [Gaussian block identity](LoopCoefficients.md#the-principal-gaussian-block-identity) checks the quadratic input to that construction.

## Periodic curvature gain

For $M$ microscopic cells per intermediate spacing and $s=2^k$, [the angular lift](../KSRefinement/AngularLift.lean) averages the microscopic slab solution at ratio $Ms$ over blocks of size $M$ and divides by $s$. It agrees with the kernel used for the hierarchy. Its straight block is exactly the input. [Restoring the endpoint paths](../KSRefinement/AngularConstraint.lean) copies a gradient to the cell walls, then fixes the fine trees. Both changes preserve curl. [The finite periodic construction](../KSRefinement/AngularGrid.lean) allows arbitrary positive periods.

[The three-color lift](../KSRefinement/AngularMargin.lean) is a right inverse of the actual constraint matrix. If every component of the input curl is bounded by $K$, every component of the output curl is bounded by $C(c)s^{-2}K$. For any fixed $D>0$ the latter is at most $K/(D s^{49/100})$ for all sufficiently large groups, uniformly in $M$ and the periods. [The periodic minimum theorem](../KSRefinement/GaussianMinimum.lean) identifies this lift with a constrained minimizer of the assigned quadratic density. The [nonlinear comparison](Uniformity.md#linearized-equations-on-a-patch) and the [periodic cutoff](Uniformity.md#cutoff-for-the-gaussian-input) give the [interior margin required by (7)](Uniformity.md#preliminary-and-repeated-plaquette-margins) under regularity and color symmetry.

## Why the classical assignment is triangular

[Envelope.assignment](../KSRefinement/Envelope.lean) proves (14) by squeezing each difference quotient between the two perturbation values at minimizers on a common feasible set. It uses minimization of the sum only. Continuity of the perturbation values along the segment suffices.

The ray parameter $t$ in the following estimates measures the size of the background field. [Envelope.critical_displacement](../KSRefinement/CriticalShift.lean) applies quadratic growth in the chart to two minima whose energies differ by a perturbation starting at degree $k$. The change of the minimizing coordinates is $O(t^{k-1})$. For each individual root, the nonlinear density has first differences bounded by $O(t^2)$ times the displacement. Thus [Envelope.root_variation](../KSRefinement/RootVariation.lean) places this contribution in $O(t^{k+1})$, including $k=3$. A degree-$k$ input evaluated on the first-order field accounts for the full degree-$k$ change.

[TaylorForm.lean](../KSRefinement/TaylorForm.lean) realizes the weighted arrays as continuous multilinear forms on fields with polynomial growth. [FieldLift.lean](../KSRefinement/FieldLift.lean) proves exact substitution. [RayTaylor.lean](../KSRefinement/RayTaylor.lean), [FormPolarization.lean](../KSRefinement/FormPolarization.lean) and [SymmetricArray.lean](../KSRefinement/SymmetricArray.lean) recover the symmetric coefficient array from ray evaluations. [Rooted.Hierarchy.Assignment.step](../KSRefinement/RootAssignment.lean) then proves (15) from the specified assignments, Taylor expansions, chart bounds and minimum comparisons for the functions before truncation.

## Periodic slab energy

[The full slab equations](../KSRefinement/SignalEquation.lean) follow by summing the point-source equations on bounded inputs, including the pinned velocity correction. [The periodic summation identity](../KSRefinement/SignalPeriod.lean) converts the assigned density to a microscopic sum divided by $M^3$. [Periodic stationarity](../KSRefinement/PeriodicStationary.lean) cancels the first variation for every velocity correction of zero mean. [The endpoint formula](../KSRefinement/EndpointPower.lean) then expresses $2c$ times the assigned energy through the two squared electric displacements and a magnetic term. The latter pairs the spatial curl at the left endpoint with the magnetic flux integrated against the two adjacent linear time weights. These results concern the time interpolation at fixed microscopic endpoints.

[The time-moment recursion](../KSRefinement/OscillatorMoment.lean) and [the pinned oscillator calculation](../KSRefinement/PinnedOscillator.lean) give the two magnetic moments in terms of $S_1,S_2,S_3$. The denominator $S_1$ is at least one, including at zero spatial frequency. [Periodic summation by parts](../KSRefinement/SpatialMode.lean) transfers the spatial Laplacian to a test function. [Projecting the adjacent intervals](../KSRefinement/FluxProjection.lean) gives the [magnetic multiplier](../KSRefinement/MagneticWeight.lean) $2c(S_2-u S_3)/S_1$ from the Fourier Hessian. [The plane-wave identity](../KSRefinement/MagneticPlane.lean) holds at every alias of a periodic coarse character. [The energy identity for finite sums](../KSRefinement/MagneticSynthesis.lean) assumes a representation of the microscopic spatial curl by such waves. [Uniqueness of the periodic velocity](../KSRefinement/PeriodicSlabLaw.lean) gives the [common microscopic action](../KSRefinement/SlabNormalization.lean). For $M>0$, the energy of the assigned field equals $1/M$ times the unit-mesh action of its extension. Fields with the same curl have equal assigned energy. [The principal momenta](../KSRefinement/FiniteMomentum.lean), [orthogonality at all aliases](../KSRefinement/DistinctAliases.lean) and [the finite Parseval identity](../KSRefinement/FiniteSynthesis.lean) give the normalization for a synthesis in complex coefficients. [Completeness](../KSRefinement/CompleteAliases.lean) uses Mathlib's basis of characters and a bijection onto all microscopic characters. [The fine curl and block symbols](../KSRefinement/GridExpansion.lean) on this expansion agree with the Fourier circulations and the constraint matrix $L$. [The microscopic energy](../KSRefinement/PeriodicAction.lean) equals the number of microscopic sites times the sum of mode actions. [The explicit response](../KSRefinement/PeriodicResponse.lean) realizes the minimizing saddle solution at every frequency.

[Periodic minimization](../KSRefinement/PeriodicMinimum.lean) compares the extension with every real competitor of the same block. The intermediate average of the microscopic extension still minimizes at ratio $M$. Its energy in angular units is the input assigned energy at ratio $Ms$ divided by $s$. [The tree-fixed theorem](../KSRefinement/GaussianMinimum.lean) restores the raw constraint in all three colors. It proves both the optimal value and the minimizing inequality for the matrix used by the classical chart. [The Euler equation](../KSRefinement/GaussianStationary.lean) yields uniqueness, an exact energy difference formula and a multiplier computed with the finite-range section. The gap on the kernel is uniform over both periods and every incoming ratio.

## Regular fields and assigned energy

[BlockConstraint.lean](../KSRefinement/BlockConstraint.lean) proves the right inverse property for the averaged tent lift. [CurlExtraction.lean](../KSRefinement/CurlExtraction.lean) controls a coarse curl by the assigned quadratic powers in nearby cells. [SignalGauge.lean](../KSRefinement/SignalGauge.lean) proves invariance under the rooted tree gauge. [AssignedColors.lean](../KSRefinement/AssignedColors.lean) identifies the sum over the three color components with the quadratic density. [RootTransition.lean](../KSRefinement/RootTransition.lean) compares the two local tree conventions.

For short slabs, [QuadraticCoercivity.lean](../KSRefinement/QuadraticCoercivity.lean) proves the Gaussian lower bound on sufficiently regular periodic fields. [TrialCoercivity.lean](../KSRefinement/TrialCoercivity.lean) controls the full polynomial action for a regular interaction. The positivity and smallness hypotheses are explicit, including the admissible decay rate.

## Scope

The interacting one-step integrals require additional estimates beyond the derivative at identity and the domain of the hard constraint. [Block.uniform](../KSRefinement/BlockCutoffs.lean) gives a bound under its input recursion. [SourceAssembly.lean](../KSRefinement/SourceAssembly.lean) verifies regularity for the specified finite diagrams. The physical proof constructs the coefficients by [the stationary minimum and the shell expansion](LoopCoefficients.md), using the [nonflat inverse and Morse estimates](Uniformity.md). The [status guide](Status.md) distinguishes this argument from the earlier conditional formulations.
