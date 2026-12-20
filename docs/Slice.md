# From the periodic gauge to slice estimates

## The global small gauge

[Gauge.global_small_gauge](../KSRefinement/GaugeAngle.lean) proves the lemma of §7 for three independent periods. If every plaquette has class angle at most $\delta$ and the three periods are at least $n>0$, a periodic gauge makes every transformed link have class angle at most
$$
 C\big(\sqrt{\delta}+1/n\big)
$$
for an absolute $C$. The conclusion includes zero curvature and arbitrary winding holonomies. The theorem provides existence for each field. It gives no regularity or equivariance of the selection as the field varies.

[GaugePeriodic](../KSRefinement/GaugePeriodic.lean) first gives the chordal estimate and its specialization to spatial periods $N,N$ and time period $T$. The chord is $2\sin(\theta/2)$ for class angle $\theta$. The proof uses both $2\theta/\pi\le 2\sin(\theta/2)$ and $2\sin(\theta/2)\le\theta$.

### Quantitative extension

[GaugePacking](../KSRefinement/GaugePacking.lean) samples the upper hemisphere above a cube in the three imaginary coordinates. An $m$ by $m$ by $m$ grid gives $m^3$ points separated by $1/(2m)$. [GaugeBoundary](../KSRefinement/GaugeBoundary.lean) bins two coordinates on each face. For a boundary map with Lipschitz constant $A/s$ on a cell of side lengths between $s$ and $2s$, at most $6(K+1)^2$ bins suffice at image radius $2A/K$. Take $K=(\lceil16A\rceil+1)m$ and then choose $m$ large enough in terms of $A$. The packing has more points than bins, so the image omits a ball of radius $1/(8m)$. The [inversion and extension argument](../KSRefinement/Gauge.lean) now applies directly to the vertex data. Collapsed coordinates are permitted.

[GaugeRoutes](../KSRefinement/GaugeRoutes.lean) derives the required boundary Lipschitz estimate from neighboring pairs. On one face use monotone paths through the coordinatewise minimum. On two intersecting faces pass through a common vertex. On opposite faces the separation is at least $s$. [GaugeCell](../KSRefinement/GaugeCell.lean) uses the axial plaquette strips in [AxialCurvature](../KSRefinement/AxialCurvature.lean) to bound the link error in the local frame by $4/s$ whenever $s^2\delta\le1$. It transports the boundary data into this frame, extends them and restores the original frame.

### Consistency across the periodic grid

[GaugeIntervals](../KSRefinement/GaugeIntervals.lean) puts any integer remainder into the last interval. [GaugeSkeleton](../KSRefinement/GaugeSkeleton.lean) assigns each vertex its minimal cell, whose relative interior contains it. Every boundary vertex has lower dimension, and each fine edge lies in the minimal cell of one endpoint because successive cuts are at least two units apart. [GaugePasting](../KSRefinement/GaugePasting.lean) uses a single choice of extension for translated cell data. Periodic copies therefore agree. Filling one dimension at a time preserves all values from the previous stage.

After three stages, take $s=\lfloor1/(\sqrt\delta+1/n)\rfloor$ when this is at least two. For larger curvatures or smaller periods the diameter bound suffices. The constants in all three extensions are independent of the periods.

## Initial field under the physical replay

[GaugeSelection](../KSRefinement/GaugeSelection.lean) gives a measurable choice for the finite spacetime grids. The admissible gauges under a strict uniform bound form an open set because there are finitely many links. Increasing the constant slightly makes this set nonempty on the retained configurations. Taking the first qualifying gauge from a countable dense sequence is measurable. This argument makes no measurability assumption about the individual choices in the cell construction.

For $S=1/(N2^i)$, the terminal cutoff in Wilson cost is $cS^{49/50}$. Passing from cost to chordal curvature and then to a uniform gauge takes two square roots. [GaugeInitial](../KSRefinement/GaugeInitial.lean) absorbs the inverse-period term to give a link bound of order $S^{49/200}$. [InitialConnection](../KSRefinement/InitialConnection.lean) uses the colored coarse-edge array of the hard constraint. Exponentiating its logarithms recovers every gauge-transformed link, including temporal links. Its physical connection, obtained by dividing by $S$, has supremum norm at most $C S^{-4/5}$ on the retained grid for sufficiently small $S$.

[Trajectory.replay_initial](../KSRefinement/ReplayInitial.lean) proves this initial-field hypothesis of §8 for the constructed trajectory. The reverse direction of the likelihood comparison implies absolute continuity with respect to the conditioned physical law, so the entire retained history holds almost surely. The terminal frame is chosen once for all finer cutoffs. No additional exceptional probability is charged for selecting it.

The later sections treat fine fluctuations and their heat-averaged products. The [lattice Wilson-flow argument](WilsonFlow.md) applies these estimates to the nonlinear evolution.

## Quantile coupling on a shrinking box

[Shell.uniform_draw](../KSRefinement/ClippedPolynomial.lean) is a one-step statement with a variance threshold independent of the coordinate counts. It applies to the five-term shell perturbation with row bound $D$, an overlap identity and the regular-box inclusions. Suppose the absolute coordinate derivatives of the full potential at zero fluctuation are at most $Hd$. For variance $t$, it supplies a measurable map $F$ of a vector of independent standard normals, with
$$
 \|F(z)-\sqrt{t}\,z\|_\infty
 \le (H+5D)(d+c t^{49/100})t.
$$
The decoded law differs from the normalized original measure in total variation by at most $4|J|\exp(-(c^2/8)t^{-1/50})$, where $|J|$ is the dimension of the tilted Gaussian. The quantile map sends the smaller input box into the actual overlap.

* [ClippedQuantile](../KSRefinement/ClippedQuantile.lean) projects the argument of the potential onto the closed box by clipping individual coordinates. The projection is nonexpansive in the sum of coordinate distances. The local slope therefore suffices for the global weight-ratio inequality used in the conditional quantile construction.
* [ClippedOverlap](../KSRefinement/ClippedOverlap.lean) uses equality of the weights on the interior. Of the two normalized tilted measures, the one with the larger partition function has smaller density there. Its restriction to the box, after decoding, is dominated by both probability laws.
* [ClippedDraw](../KSRefinement/ClippedDraw.lean) charges the lost Gaussian mass. The absolute derivative rows then control the change of the slope with the fluctuation coordinate without a factor of the dimension.

### The first derivative for the physical chart

[ShellChart.chart_draw](../KSRefinement/TiltPotentialSlope.lean) now gives this draw for the actual five coefficients of a regular color-invariant interaction and an adequate chart. If every coarse link has chordal distance at most $d$ from the identity and a box of radius $R$ fits in the torus, the deviation is at most
$$
 L\left(d+e^{-\eta R}+c t^{49/100}\right)t .
$$
The constants are chosen before the periods, the incoming ratio and the background. Here the overlap and box inclusions remain hypotheses on the measure being decoded.

* [TiltFirstZero](../KSRefinement/TiltFirstZero.lean) differentiates the local invariance of each coefficient under simultaneous color rotations. The identity and the three half-turns sum to zero on the source space, so every first derivative vanishes at the trivial field.
* [TiltSlopeLocality](../KSRefinement/TiltSlopeLocality.lean) compares one coordinate derivative on two tori by pairing the terms near that coordinate and bounding the tails. It includes the differentiated logarithmic determinants and Haar correction.
* [InteriorFamily](../KSRefinement/InteriorFamily.lean) proves a volume-independent interior derivative bound for families of scalar functions. It uses subexponential bounds on one more derivative and exponentially accurate approximations from the preceding volume. Each function may choose its own approximation.
* [TiltCubeSlope](../KSRefinement/TiltCubeSlope.lean) applies the estimate to periodic cubes. [TiltSmallSlope](../KSRefinement/TiltSmallSlope.lean) integrates the derivative from the identity and compares the given background to a centered periodic copy of its link logarithms. This last comparison accounts for the exponentially small term.

## Identifying the backward kernel

[TrimBounds.overlap](../KSRefinement/SliceOverlap.lean) retains the measured free links in the Morse change of variables. On the whole retained region the cutoff is inactive. The two hard solutions with different chart radii agree, and the smooth reconstruction returns the selected links. [ShellChart.physical_draw](../KSRefinement/ChartOverlap.lean) now gives the preceding draw for the sharp fine-link trial measure whenever the radii, support and central margin in `Window` hold.

[Route.Steps.reverse_law](../KSRefinement/ReplayConditional.lean) identifies the conditional law used for the actual replay. At a step with the small input and output cutoffs, for almost every coarse field under the corresponding replay marginal, the image of the backward kernel under `Trial.readFine` is the normalized fiber law whenever it has positive finite mass. This map reindexes the fine periods and fixes the internal tree. The theorem allows any energy constant in the positive scalar multiplier of the fiber. The draw above supplies positivity and finiteness at the chosen chart energy.

1. [OpenFiber](../KSRefinement/OpenFiber.lean) applies the moving-center density identity to open subsets of the retained free links. [SelectedEvent](../KSRefinement/SelectedEvent.lean) evaluates the corresponding events of the fiber measure.
2. [FreeEventDensity](../KSRefinement/FreeEventDensity.lean) includes the exact tree average. [AlignedEvent](../KSRefinement/AlignedEvent.lean) proves that the actual endpoint factors through the reindexed free links and carries the event identity to the spacetime grids.
3. [CountableConditional](../KSRefinement/CountableConditional.lean) tests the conditional distribution on finite intersections of a countable topological basis. One null set suffices for all Borel events and all normalizing factors. [TrialConditional](../KSRefinement/TrialConditional.lean) applies this result to the restricted trial pushforward.
4. The comparison of stopped and reconstructed measures gives absolute continuity of the replay marginal with respect to this pushforward, including the later cutoffs.

## Conditional draws along the physical replay

[Trajectory.replay_draws](../KSRefinement/PhysicalDraws.lean) combines the measurable initial choice with all the one-step statements. For every positive coarse cutoff there are common $z,d_0>0$, $L\ge0$ and a threshold for the terminal level. For every finer cutoff, on a set of full replay measure, at **every** step and for **every** periodic gauge giving coarse link distances at most $d\le d_0$, the following hold.

* Fix the internal tree of the sampled fine field. Extend the chosen coarse gauge to the fine vertices by keeping its value constant in each cell. The law of this representative under the backward kernel differs by at most $4|J|\exp(-(z^2/8)t^{-1/50})$ in total variation from the law of the smooth reconstruction evaluated at $F(\xi)$.
* Here $t$ is the physical incoming variance, $J$ is the source index set, $\xi$ is a vector of independent standard normals and $F$ is measurable in $\xi$. For all $\xi$,
  $$
    \|F(\xi)-\sqrt t\,\xi\|_\infty\le L(d+t^{49/100})t.
  $$
  On the smaller normal box $F(\xi)$ lies in the shrinking shell box.

[SelectedGauge](../KSRefinement/SelectedGauge.lean) transports the exact constraint solution throughout the retained set, using the sharp bound only on its physical coordinate. [SelectedReadout](../KSRefinement/SelectedReadout.lean) identifies the effect on spacetime links. [SelectedDensityGauge](../KSRefinement/SelectedDensityGauge.lean) and [SelectedLawGauge](../KSRefinement/SelectedLawGauge.lean) prove the pointwise density identity and then the equality of the normalized laws after a change of variables with absolute determinant one. Thus rotation of the input frame needs no new exceptional set or error term.

[DrawScale](../KSRefinement/DrawScale.lean) absorbs the finite-volume error into the bound using $t=\rho/(N2^i)$ and the upper bound on the stride. [RecoveryBounds](../KSRefinement/RecoveryBounds.lean) uses both the preliminary and repeated central margins. [RecoveryRoute](../KSRefinement/RecoveryRoute.lean) transfers the estimates to one full-measure set for the entire route.

## Passing to a joint normal event

[Trajectory.tracking_bound](../KSRefinement/PhysicalTracking.lean) works on the product of unrestricted standard normal vectors for all steps of a physical route. Write $E$ for a measurable exceptional event in this product, $D$ for a measurable exceptional event of the original fine field, and $S$ for the terminal spacing. Under the deterministic tracking condition below, for any fixed $q>0$ and all sufficiently small $S$ it gives
$$
 \mathbb P_{\rm replay}(D) \le \mathbb P_{\rm normals}(E)+2\exp(-q S^{-1/200}).
$$
The threshold can depend on $q$. It is independent of the finest cutoff. The two extra terms cover clipping and violation of $\|\xi_r\|_\infty<r^{-1/200}$ at any step. [RouteSpacing](../KSRefinement/RouteSpacing.lean), [RouteClipping](../KSRefinement/RouteClipping.lean) and [RouteOverflow](../KSRefinement/RouteOverflow.lean) bound their costs using the exact free-coordinate count bound and the geometric decrease of the spacings.

The [tracking condition](../KSRefinement/RouteTracking.lean) is a relation between the physical state at a level and the normal inputs. It must hold initially with the proved gauge bound. At an intermediate level with some successful completion of the already drawn inputs, it must supply a small representative. It must advance for every admissible normal perturbation and matching fine representative that still permits success. At the finest level the relation must imply $D$ does not occur whenever the inputs are successful.

* [ConditionalScore](../KSRefinement/ConditionalScore.lean) compares expected failure probabilities on two spaces when only the laws of their readouts are close. It disintegrates one score over the readout. Setting the integrand to zero off the matching fiber and on a null exceptional set preserves its mean and gives a pointwise bound against the other score.
* [RefreshCoordinate](../KSRefinement/RefreshCoordinate.lean) and [RemainingScore](../KSRefinement/RemainingScore.lean) integrate out the unrevealed normal inputs. [ReplayScore](../KSRefinement/ReplayScore.lean) does the same with the physical reverse kernels. Both operations preserve the respective means.
* [TrackingStep](../KSRefinement/TrackingStep.lean) compares these scores for each fixed past and adds twice the one-step total variation error. [TrackingTransfer](../KSRefinement/TrackingTransfer.lean) iterates this comparison. This avoids any assumption of joint measurability of the frame and quantile choices. It does not construct a jointly measurable coupling of the whole path.

[Trajectory.histories_of_normals](../KSRefinement/NormalHistories.lean) applies the comparison to failure of the actual flowed-loop estimate. The [reduction to explicit fields](#wilson-comparison-on-explicit-fields) below supplies the relation under a comparison on the normal product.

## Derivatives at nonzero fluctuation

[CubeExpansion](../KSRefinement/CubeExpansion.lean) works with background logarithms on the cover and independent Morse coordinates on a cubic torus of side $i+1$. For every finite $n$, under regularity of the input interaction, there is a fixed product ball and a subexponential sequence $u(i)$ bounding the joint derivatives of the reconstructed free variables and their absolute angles through order $n$. The radius and majorant are independent of the incoming ratio. The radius can depend on $n$.

* [EntryAverage](../KSRefinement/EntryAverage.lean) differentiates the weighted Hessian integral along the entire displaced segment with a moving center. [CubeMorse](../KSRefinement/CubeMorse.lean) uses the smallness of the center and the displacement to keep that segment inside the energy chart, then controls the positive square root by the Sylvester equation.
* [CubeBackward](../KSRefinement/CubeBackward.lean) differentiates the actual inverse on a product ball. The cutoff is inactive there. The inverse size estimate places the graph inside the forward chart, and injectivity selects the branch at every point. The final hard constraint uses the existing joint implicit estimate.

The direct estimates contain dimension factors. The following argument removes them for the centered cubic approximations.

## One-step Taylor estimate on rectangular lattices

[ReconstructionTaylor](../KSRefinement/ReconstructionTaylor.lean) proves a uniform estimate in the tree frame. Write $p=(B,w)$ for the coarse link logarithms and Morse coordinates, with the joint maximum norm. Write $\Psi(p)$ for the absolute logarithms of the free fine links. Each row of the approximating map $\Psi_i$ uses a cube of side $i+1$ centered at that row's parent cell. The two derivatives $L_i$ and $H_i$ are taken at zero. For any common box radius $R\ge0$ satisfying $2R<\min(N,T,i+1)$,

$$
 \bigl\|\Psi(p)-L_i p-\tfrac12 H_i(p,p)\bigr\|_\infty
 \le A e^{-\eta R}+C\|p\|_\infty^3 .
$$

For a regular interaction and an adequate chart the radius of the input ball, $A,C$ and $\eta>0$ are independent of the periods, the cube side and the incoming ratio. The [operator bounds](../KSRefinement/ReconstructionRectangle.lean) for $\Psi_i$ hold through every fixed finite order on a sufficiently small ball. The finite-volume term accounts for comparing actual values of $\Psi$ with $\Psi_i$. No equality of derivatives on different periods is assumed.

* [ReconstructionLocal](../KSRefinement/ReconstructionLocal.lean) combines the interior estimates for the inverse Morse map, the center and the nonlinear constraint. [ReconstructionAngles](../KSRefinement/ReconstructionAngles.lean) restores the reference link. Agreement on a box bounds the central discrepancy by an exponential in its radius.
* [ReconstructionNoise](../KSRefinement/ReconstructionNoise.lean) uses the signed displacement of the parent cell and the edge's offset inside it. This gives compatible restrictions from the cover. [ReconstructionPull](../KSRefinement/ReconstructionPull.lean) proves contractivity of the two pullbacks and exact recovery of the fluctuation variables. [ReconstructionCubes](../KSRefinement/ReconstructionCubes.lean) uses one more derivative and exponential comparison between successive cube sizes to obtain a common bound.
* [TaylorBall](../KSRefinement/TaylorBall.lean) proves a norm bound on the cubic remainder using two mean value estimates. [TaylorTail](../KSRefinement/TaylorTail.lean) applies interpolation to the difference between a scalar output and the same output with distant inputs removed. [ReconstructionDecay](../KSRefinement/ReconstructionDecay.lean) gives exponential operator bounds for both discarded parts.

For $i\ge\max(N,T)$, [ReconstructionRows](../KSRefinement/ReconstructionRows.lean) proves the following bounds with a common positive rate $\theta$ and finite constant $D$. Here $d_j$ is the distance in parent cells from output $e$ to input $j$, including both types of input. The [finite sums](../KSRefinement/ReconstructionKernel.lean) recover the actual derivatives of the approximating map.

$$
 \sum_j e^{\theta d_j}|(L_i)_{ej}|\le D,\qquad
 \sum_{j,l} e^{\theta\max(d_j,d_l)} |(H_i)_{ejl}|\le D.
$$

These results apply to one step. Subsequent sections describe the interpolating gauge, repeated linear maps and probabilistic slice estimates.

## Centering the quadratic term

[ReconstructionColor](../KSRefinement/ReconstructionColor.lean) proves simultaneous color equivariance of both derivatives under color invariance at the chosen ratio. [ReconstructionSpin](../KSRefinement/ReconstructionSpin.lean) uses the local inverse and reinserts the reference link. The fluctuation neighborhood can depend on the background. [SeparateGerm](../KSRefinement/SeparateGerm.lean) proves that equality on each such neighborhood still determines both derivatives jointly. It first establishes equality of the full gradients along the zero section, then uses symmetry for the mixed terms.

[ReconstructionCentering](../KSRefinement/ReconstructionCentering.lean) proves that $H_i(LX,MX)$ has mean zero in each output coordinate whenever $X$ is a finite product of unrestricted standard normal color triples and $L,M$ are linear maps commuting with the coordinate half-turns. The inputs can be correlated. [NormalBilinear](../KSRefinement/NormalBilinear.lean) proves integrability by finite expansion. This step establishes the cancellation for the tree-frame Hessian. See [pointwise moments](#moments-at-individual-space-time-points) and [the passage to the flowed observable](WilsonFlow.md#completing-the-deterministic-estimate) for the subsequent estimates.

## Applying the expansion to an actual replay step

[RestoredAngles](../KSRefinement/RestoredAngles.lean) identifies the full array of logarithms of the restored field in the replay condition. Write $F$ for the linear insertion of zeros on the tree bonds. Then the full array is $F\Psi(B,w)$, and $\|F\|\le1$. [RestoredInverse](../KSRefinement/RestoredInverse.lean) proves that these logarithms recover the exact links on a common small neighborhood of the identity. This uses the uniform size estimates for the stationary point and both inverse substitutions.

[RestoredPerturbation](../KSRefinement/RestoredPerturbation.lean) permits the expansion to use a different input in each term. For the actual angle inputs $p=(B,w)$, a proposed fluctuation $y$ and any proposed joint input $q$, replacing the polynomial by
$$
 F L_i(B,y)+\tfrac12 F H_i(q,q)
$$
adds at most
$$
 C\|w-y\|_\infty+C\|p-q\|_\infty(\|p\|_\infty+\|q\|_\infty)
$$
to the one-step remainder above. In particular $y$ can be the scaled independent normal draw and $q$ can drop the non-Gaussian background. [Propagation along the entire hierarchy](#propagation-along-the-physical-hierarchy) controls their accumulation over a history.

## The linear gauge correction

[ReconstructionTangent](../KSRefinement/ReconstructionTangent.lean) identifies the first derivative in the background at zero fluctuation with the constrained Gaussian lift on the comparison cube. Choose $i+1=2NT$. Both periods divide this side and $i\ge\max(N,T)$, so the weighted derivative estimates still apply. [CommensurateCube](../KSRefinement/CommensurateCube.lean) proves that each sampled background is then an exact translate of the periodic input. Translation covariance of the angular kernel yields the actual rectangular Gaussian lift in every row.

[AngularRead](../KSRefinement/AngularRead.lean) proves the following identity for the full array, where $s=2^k$, $M=2^m$, $B=\mathrm{angular}(M,s,c)v$ is the averaged lift in angle units and $\nabla$ is the forward difference.
$$
 F L_i(v,0)=B+\nabla g(v).
$$
[AngularPrimitive](../KSRefinement/AngularPrimitive.lean) constructs $g$ directly from the difference between the straight and raw blocking rules and the final tree paths. Its rows are [finite stencils on $B$](../KSRefinement/AngularPotential.lean) repeated over cells. [AngularMove](../KSRefinement/AngularMove.lean) proves periodicity, including across the seam of the physical torus. Under the convention $U_{xy}\mapsto h_x U_{xy}h_y^{-1}$ the derivative of $h=\exp g$ contributes $-\nabla g$.

## Physical interpolation through arbitrary depths

[PhysicalProlongation](../KSRefinement/PhysicalProlongation.lean) defines $P_{M,s}=s\,\mathrm{angular}(M,s,c)$ in physical units. For positive ratios and every periodic input [ProlongationLaw](../KSRefinement/ProlongationLaw.lean) proves
$$
 P_{M,1}=I,\qquad P_{M,s}P_{Ms,r}=P_{M,sr},\qquad P_{M,s}v=v
 \ \text{for directionwise constant }v .
$$
The composition proof uses the exact intermediate projection identity for the slab, and constant reproduction uses the harmonic mode. [ProlongationRows](../KSRefinement/ProlongationRows.lean) bounds the exponentially weighted absolute sums of the periodic rows of $P_{M,s}$ and of $s$ times its forward differences. The bound depends only on $c$ and the chosen rate below the slab decay rate. In particular it is independent of both ratios. Distances use the coarse parent of the output tail. [WeightedStencil](../KSRefinement/WeightedStencil.lean) obtains absolute sums by testing the signed weights directly on the torus.

[PrimitiveGrowth](../KSRefinement/PrimitiveGrowth.lean) transfers the estimate to the finite stencil for $g$. [LinearGaugeBounds](../KSRefinement/LinearGaugeBounds.lean) proves both a maximum-norm estimate and an exponential absolute row bound for $g$ with constants allowed to depend on the grouping length $k$. This dependence is for the one-step gauge correction only. These are linear estimates. The expansion of the exponentiated gauge and control over the complete coupled history require additional arguments.

## The adjusted representative and its Taylor bound

[GaugeTriple](../KSRefinement/GaugeTriple.lean) analyzes a link with tail gauge $a$, link logarithm $b$ and head gauge $d$. The derivative of the logarithm of $\exp(a)\exp(b)\exp(-d)$ at zero is $a+b-d$. Its Hessian commutes with simultaneous color rotations. [AdjustedJets](../KSRefinement/AdjustedJets.lean) uses this Hessian on the linearized triple at each output and adds the inserted tree-frame Hessian. [AdjustedLinear](../KSRefinement/AdjustedLinear.lean) proves that the resulting first coefficient is exactly $B+\mathrm{noiseFirst}(w)$, with $B$ as in the linear gauge identity.

[AdjustedControl](../KSRefinement/AdjustedControl.lean) gives a uniform ball, maximum-norm estimates for both coefficients and a cubic estimate for the adjusted field. [TaylorSubstitution](../KSRefinement/TaylorSubstitution.lean) handles the finite-volume error separately before expanding the link product. Write $p=(v,w)$, $y$ for a proposed fluctuation, $q$ for a proposed joint input, and $H'$ for the adjusted second coefficient. For $2R<\min(N,T)$ and $R\ge0$, [AdjustedPerturbation](../KSRefinement/AdjustedPerturbation.lean) proves that replacing the adjusted field by
$$
 B+\mathrm{noiseFirst}(y)+\tfrac12 H'(q,q)
$$
costs at most
$$
 C\left(e^{-\mu R}+\|p\|^3+\|w-y\|+
   \|p-q\|(\|p\|+\|q\|)\right).
$$
[AdjustedFrame](../KSRefinement/AdjustedFrame.lean) proves that the output coordinates recover the exact links in the new frame. [AdjustedReplay](../KSRefinement/AdjustedReplay.lean) composes the tree gauge on the aligned fine replay, the inherited coarse frame and the new periodic correction. Thus the resulting logarithms are on the orbit of the physical fine state whenever the replay identity holds. These estimates are for a single step.

## Centering and decay in the adjusted gauge

[AdjustedSpin](../KSRefinement/AdjustedSpin.lean) and [AdjustedCentering](../KSRefinement/AdjustedCentering.lean) prove covariance of the new noise map and the full second coefficient under simultaneous color rotations for color-invariant inputs. In particular $H'(LX,MX)$ is centered, coordinate by coordinate, for color-equivariant linear images of the same unrestricted normal vector.

[InsertedRows](../KSRefinement/InsertedRows.lean), [TripleRows](../KSRefinement/TripleRows.lean) and [AdjustedRows](../KSRefinement/AdjustedRows.lean) prove the exponential absolute row estimates for the adjusted linear and bilinear maps. Moving from the output tail to its head costs at most one coarse cell. The new Hessian term is bounded by the product of two weighted linear sums. The estimates include all fine outputs and both kinds of input axes. The kernel expansions are finite equalities on the physical periods. The [uniform heat estimates](#uniform-heat-estimates-on-the-actual-normal-history) apply these expansions after spatial smoothing.

## Propagation along the physical hierarchy

[GroupedAdjustment](../KSRefinement/GroupedAdjustment.lean) takes a common radius, cost and decay rate over all allowed group lengths. [LevelConnection](../KSRefinement/LevelConnection.lean) returns the output coordinates to the exact physical periods. [LevelInterpolation](../KSRefinement/LevelInterpolation.lean) and [RouteConnection](../KSRefinement/RouteConnection.lean) give continuous linear interpolation maps on these finite fields, exact composition, and a uniform maximum-norm estimate independent of depth.

Use route indices $0,\ldots,J$, with $0$ the finest level. Write $P_{ji}$ for propagation to index $j$ from $i\ge j$. [RouteGaussian](../KSRefinement/RouteGaussian.lean) defines $Z_j$ on the joint normal vector as the sum of propagated fresh draws. [RouteQuadratic](../KSRefinement/RouteQuadratic.lean) defines each quadratic source $J_i$ using the Gaussian background and fresh normal and propagates them by the same maps. Both constructions depend only on the input coordinates at indices at least $j$.

[RouteExpansion](../KSRefinement/RouteExpansion.lean) verifies the angle-to-physical rescaling of the actual replay step, its orbit identity and its local error estimate. [RouteDuhamel](../KSRefinement/RouteDuhamel.lean) proves the algebraic identity in (T3), writing $e_i$ for each remaining step error.
$$
 A_j-Z_j=P_{jJ}A_J+\sum_{i=j}^{J-1}P_{ji}J_i+\sum_{i=j}^{J-1}P_{ji}e_i.
$$
The identity itself is valid for arbitrary fields with the residual defined by subtraction. Quantitative control of these residuals requires the small-field estimates along the orbit.

## Small fields and quantitative reconstruction

[RoutePowers](../KSRefinement/RoutePowers.lean) writes $X=r^{-1/200}$ at the current spacing and $U=S^{-1/200}$ at the coarsest spacing. [GaussianSize](../KSRefinement/GaussianSize.lean) bounds the Gaussian field by $B X^{101}$ whenever all the normal coordinates used so far are below their cutoffs. The estimate includes every further direct interpolation.

[RouteWindow](../KSRefinement/RouteWindow.lean) controls the finite-period correction. [RouteJoint](../KSRefinement/RouteJoint.lean) and [RouteError](../KSRefinement/RouteError.lean) compare the actual and Gaussian chart inputs. For the non-Gaussian field the cost per step is a constant times $U^{160}/X+X^2$. [DriftStability](../KSRefinement/DriftStability.lean) absorbs this cost by proving the stronger induction bound
$$
 \|P_{ij}(A_j-Z_j)\|_\infty + U^{161}/X
 \le B(U^{160}+X^3), \qquad i\le j.
$$
[RouteBudget](../KSRefinement/RouteBudget.lean) chooses the constants before fixing the starting mesh. [RouteSegment](../KSRefinement/RouteSegment.lean) proves the induction for every partial path that obeys the coupling, the coordinate cutoffs and the initial connection bound. No estimate depends on the number of steps.

[RouteResidual](../KSRefinement/RouteResidual.lean), theorem `KS.Tile.Route.Segment.t3`, proves the identity above and
$$
 \|e_i\|_\infty \le C S^{-12/5} r_i^{47/100}
$$
for each complete such path starting sufficiently fine. Here $r_i$ is the fine spacing of step $i$. The hypotheses are deterministic. This proves the error estimate in (T3), independently of the spatial heat and probability estimates in (T1) and (T2).

## Wilson comparison on explicit fields

[SegmentStart](../KSRefinement/SegmentStart.lean) initializes a partial path from the selected periodic gauge. [SegmentExtension](../KSRefinement/SegmentExtension.lean) keeps the logarithms of all the previous endpoints. [SegmentAdvance](../KSRefinement/SegmentAdvance.lean) chooses the next frame and gap before the draw. Every admissible draw with a possible successful completion satisfies the cutoff and extends the path. The proof applies the induction above at each parent.

[SegmentObservable](../KSRefinement/SegmentObservable.lean) proves the route visits the grouped comparison level, even with an initial short group. It identifies the two Wilson products with those computed on the reconstructed fields by separate gauge invariance at each scale.

[Trajectory.refinement_of_fields](../KSRefinement/FieldComparison.lean) proves (P) given `FieldComparison`. For any fixed initial and residual costs, this hypothesis asks for one measurable exceptional set in the independent normals for each route and comparison level. Its probability must be bounded by the stated rare tail. Off this set [Good](../KSRefinement/Observe.lean) must hold simultaneously for all initial connections and residuals satisfying the bounds in (T3). The heat estimates below address the stochastic part of this condition. The hypothesis involves no conditional draw, frame choice or tracking relation.

## Centering along the entire route

[RouteNormalLaw](../KSRefinement/RouteNormalLaw.lean) identifies the joint law with one product of independent real standard normals indexed by the disjoint union of the step axes. [RouteRotation](../KSRefinement/RouteRotation.lean) and [RouteSpin](../KSRefinement/RouteSpin.lean) commute simultaneous half-turns with direct interpolation, the Gaussian field and the bilinear response. The interaction is required to be color invariant at every incoming ratio, as holds along the physical trajectory.

[RouteCentering](../KSRefinement/RouteCentering.lean) gives integrable, mean-zero quadratic terms under the unrestricted product law. This includes the contribution of any ordered pair of shells to any one step and the whole propagated quadratic field. [RouteDiagonal](../KSRefinement/RouteDiagonal.lean) proves the stronger coefficient identity that every pair with the same input color vanishes. In particular every diagonal coefficient is zero, independently of the number of scales.

## Probability bounds from coefficient estimates

[EvenMoments](../KSRefinement/EvenMoments.lean) and [QuadraticStein](../KSRefinement/QuadraticStein.lean) use the [adapted Yang–Mills integration-by-parts identity](../KSRefinement/YMStein.lean) for the independent real normal coordinates. Let $X$ have this full product law and $Q(X)=\sum_{i,j} A_{ij} X_i X_j$, with $A_{ii}=0$ for every $i$. The array can be nonsymmetric. [MixedMoments](../KSRefinement/MixedMoments.lean) and [QuadraticMoments](../KSRefinement/QuadraticMoments.lean) give
$$
 {\mathbb E}|w\cdot X|^{2m}\le (2m\|w\|_2^2)^m,\qquad
 {\mathbb E}|Q(X)|^{2m}\le (32m^2\|A\|_F^2)^m.
$$
The constants do not involve the number of coordinates. The zero-diagonal condition follows for the bilinear color maps above.

[GaussianFormTail](../KSRefinement/GaussianFormTail.lean), [RouteFormTail](../KSRefinement/RouteFormTail.lean) and [NormalTests](../KSRefinement/NormalTests.lean) turn these into probability estimates. For $u\ge 1$ and threshold $a>0$, the chance of absolute value at least $a$ is at most $e^{-u}$ if $a^2\ge16u\|w\|_2^2$ in the linear case or $a^2\ge512u^2\|A\|_F^2$ in the quadratic case. A finite family of such tests has a common exceptional set of probability at most the sum of the individual bounds. The following results give the spatially smoothed coefficient estimates and control the entire interval of heat times.

## Absolute sums on a spatial slice

The proof uses the coefficient matrices directly. [SpatialParent](../KSRefinement/SpatialParent.lean) and [SpatialDecay](../KSRefinement/SpatialDecay.lean) turn three-dimensional exponential row bounds into spatial estimates uniform over time. [SpatialSpread](../KSRefinement/SpatialSpread.lean) uses a nonnegative envelope shared by all times, orientations and colors. Its sum divided by the spatial site count is unchanged by copying it to all children of a cell.

[SpatialFamily](../KSRefinement/SpatialFamily.lean) tracks a row sum $C$ and a spatial area $\beta$. On a slice of spacing $t$, each absolute column sum is at most $C\beta/t^2$. [SpatialLinear](../KSRefinement/SpatialLinear.lean) proves the bounds for the linear draw and for direct interpolation across any number of levels. [SpatialQuadratic](../KSRefinement/SpatialQuadratic.lean) proves them for ordered pairs of input axes in the quadratic response. The first argument supplies the area. The second needs only a uniform row bound.

[AveragingRows](../KSRefinement/AveragingRows.lean) bounds the squared Euclidean norm of a row by the product of its absolute sum and its largest absolute entry. For a composition the latter entry can be estimated in two ways, using either the maximum of the inner kernel or the maximum of the outer kernel. [AveragingProduct](../KSRefinement/AveragingProduct.lean) handles an additional average following the product of two linear forms. These are the variance estimates used by the proof of (P). A separate [covariance calculation](#spatial-decay-in-the-covariance-convolution) also retains the separation of the two sites.

## Gaussian shells on the physical grids

[RouteImpulse](../KSRefinement/RouteImpulse.lean), [RouteKernels](../KSRefinement/RouteKernels.lean) and [RouteLinearFamily](../KSRefinement/RouteLinearFamily.lean) apply these estimates to the actual projected draws. With $p$ a shell spacing, a propagated linear shell has absolute row bound $C/\sqrt p$. Its spatial area is at most $(2^k p)^2$ for maximal group length $k$.

[RouteInputFamily](../KSRefinement/RouteInputFamily.lean) includes both the inherited field and the scaled fresh normal. [RouteQuadraticFamily](../KSRefinement/RouteQuadraticFamily.lean) proves an absolute row bound $C r/\sqrt{pq}$ for the quadratic source at spacing $r$ with ordered inputs $p,q$, propagated to any finer level. Its spatial area can again be taken at most $(2^k p)^2$. These are uniform coefficient bounds for all actual microscopic depths.

[RouteBand](../KSRefinement/RouteBand.lean) and [RouteSplit](../KSRefinement/RouteSplit.lean) split the field at any retained mesh $P$. The coarse term is the exact interpolated connection at $P$. The finer terms comprise linear draws below $P$, quadratic sources below $P$ with inputs on either side of the cut, and the propagated errors. [RouteGeometricTail](../KSRefinement/RouteGeometricTail.lean) bounds the sum of the errors in supremum norm by $C S^{-12/5}P^{47/100}$. The constant includes a geometric series and is independent of route length.

## Summation after spatial averaging

[AveragingProfile](../KSRefinement/AveragingProfile.lean) treats a matrix at scale $U$ whose absolute row and column sums are at most $H$ and whose maximum entry is at most $H(t/U)^2$. For an input shell of spacing $p$ and row sum $C$, the averaged row has Euclidean norm at most $HC\min(1,p/U)$. The same bounds can be used again after taking the ordered tensor product of two such rows, including shifts and different component choices.

[AveragingPairSum](../KSRefinement/AveragingPairSum.lean) and [AveragingBracketSum](../KSRefinement/AveragingBracketSum.lean) sum the gains at every spacing. For a band cut at $P$, [SmoothedBands](../KSRefinement/SmoothedBands.lean) gives the linear estimate $C H\sqrt P/U$, and $CH/\sqrt U$ on the full field. The quadratic coefficient norm is at most $C_\eta H (P/U)^\eta$ for any $0<\eta\le1/2$. [SmoothedProduct](../KSRefinement/SmoothedProduct.lean) bounds the norm for the additionally averaged product of two linear fields by
$$
 C B H G U^{-1}\min(1,(U/V)^{2/5}).
$$
Here $H,G$ are the two inner kernel bounds and $B$ is the outer bound at scale $V$. An inner first difference will use $G$ proportional to $U^{-1}$. These are coefficient estimates conditional on the stated matrix bounds. No independence between the two fields was used.

## Moments at individual space-time points

[JointMoment](../KSRefinement/JointMoment.lean), [BandMoment](../KSRefinement/BandMoment.lean) and [BracketMoment](../KSRefinement/BracketMoment.lean) transfer the coefficient estimates to the actual joint normal law. If the coefficient bound above is $D$, the $2m$-th moment of the corresponding scalar readout is at most $(6mD)^{2m}$ for any positive integer $m$. In the product estimate the colors must be distinct. [The proof](../KSRefinement/BracketMoment.lean) checks that an individual normal coordinate affects only its own color in the linear reconstruction. Thus the product's diagonal terms vanish even for different spatial offsets.

[JointMomentTail](../KSRefinement/JointMomentTail.lean) gives failure probability at most $e^{-m}$ at any positive threshold at least $12mD$. The next sections pass to simultaneous estimates over sites and a continuum of times.

## Heat kernels on the spatial lattice

[WalkWeights](../KSRefinement/WalkWeights.lean) computes the variance of the Poisson weights. [WalkAverage](../KSRefinement/WalkAverage.lean) uses that identity to bound a directed difference of the exponential of a contraction minus the identity. Factoring the square-grid semigroup into four such averages gives sup norm contraction and a gradient bound, including at time zero.

For mesh $t=1/N$, write $U=\sqrt{u+t^2}$. [SpatialWord](../KSRefinement/SpatialWord.lean) estimates every composition of $d$ forward or backward differences divided by $t$. [SpatialKernel](../KSRefinement/SpatialKernel.lean) proves the full matrix hypotheses of the preceding moment estimates for $\nabla_t^d P_u$ at $0\le u\le1$ with $H=C_d U^{-d}$. The constants are explicit and independent of $N$. Translation invariance gives the column bound. The maximum entry follows by telescoping around each cyclic direction and applying the column bounds with up to two additional differences. This argument uses neither Fourier asymptotics nor a continuum heat kernel.

### Spatial decay in the covariance convolution

The [periodic spatial distance](../KSRefinement/SpatialDistance.lean) is $d(x,y)=t$ times the maximum of the two cyclic distances in cell units. Write $H_j$ for the heat kernel at time $u$ with $j=0,1$ signed differences, each divided by $t$, and $U=\sqrt{u+t^2}$.

[WalkExponential](../KSRefinement/WalkExponential.lean) computes the exponential moment of a centered Poisson count. In [WalkEnvelope](../KSRefinement/WalkEnvelope.lean) the displacement of two opposite walks is bounded by the sum of their deviations from the common mean $u/t^2$. The exponential moment bound leaves room for one extra factor of the centered count. This gives the differentiated estimate for $u\ge t^2$. Below $t^2$, differencing two undifferentiated estimates suffices.

[HeatExponential](../KSRefinement/HeatExponential.lean) proves
$$
 \sum_y |H_j(x,y)|\exp(d(x,y)/(2U)) \le C U^{-j}.
$$
[HeatRowMass](../KSRefinement/HeatRowMass.lean) combines this bound with the maximum entry estimate above. The row with exponent $d(x,y)/(4U)$ has squared norm bounded by $C U^{-2j}(t/U)^2$.

Suppose an unsmoothed covariance matrix $V$ satisfies $|V(z,w)|\le D\exp(-r d(z,w)/p)$ with $p\ge t$ and $r>0$. For $0\le u\le 1$, set $s=\min(1/4,r/2)$. [SpatialCovariance](../KSRefinement/SpatialCovariance.lean) proves
$$
 |(H_j V H_j^\mathsf{T})(x,y)|\le
 C_{r,j} D\, U^{-2j}\min(1,p/U)^2
 \exp\!\left(-s\,d(x,y)/\max(p,U)\right).
$$
By the triangle inequality one can transfer the output weight to both heat rows and use at most half the covariance exponent. The [remaining profile](../KSRefinement/SpatialArea.lean) has total at most $C_s(p/t)^2$ on the spatial slice. [SpatialOverlap](../KSRefinement/SpatialOverlap.lean) takes the smaller of the absolute row bound and the product of this profile mass with the squared row bound. The theorem `SpatialHeat.Decays.T4` weakens the remaining exponential to every fixed inverse polynomial. The convolution theorem takes the input covariance estimate as a hypothesis. The next step supplies it for the reconstructed Gaussian shell.

### The full shell covariance estimate (T4)

For a regular interaction and positive coupling $\rho$, [RouteT4](../KSRefinement/RouteT4.lean) proves `KS.Tile.Route.uniform_T4`. For each fixed $m\in\mathbb N$ a single $C_m>0$ works for both $j=0,1$, all spatial and temporal periods, all routes and shells with spacing $p\ge t$, and $0\le u\le1$. For any two on-site component readouts $e,f$, the same signed difference word of length $j$ and any two sites,
$$
 \left|\operatorname{Cov}\big((H_j Z_{t,p}^e)(x),(H_j Z_{t,p}^f)(y)\big)\right|
 \le \frac{C_m}{U^{2j}p}\min(1,p/U)^2
 \big(1+d(x,y)/\max(p,U)\big)^{-m}.
$$
Both factors use the **same unrestricted Gaussian history**. The estimate uses spatial distance and permits the readouts to lie on different time slices. It makes no assertion about a covariance conditioned on a good event.

1. [RouteCovariance](../KSRefinement/RouteCovariance.lean) uses the [adapted Wick recursion](ExternalSources.md) with zero and one further factor to prove centering and to identify covariance with the inner product of the two coefficient rows.
2. [SpatialCellDistance](../KSRefinement/SpatialCellDistance.lean) bounds the change in distance under projection to parent cells, including across periodic seams. [SpatialLocalized](../KSRefinement/SpatialLocalized.lean) transports the exponential envelope of one input column to the output mesh in one interpolation estimate. [RouteLocalization](../KSRefinement/RouteLocalization.lean) applies this to the actual noise map. Its constants are independent of the depth of the reconstruction.
3. For each input, at least one of the two outputs is at least half their separation from its center. [SpatialColumnPair](../KSRefinement/SpatialColumnPair.lean) uses decay there and sums the other factor with the absolute row estimate. [RouteSpatialCovariance](../KSRefinement/RouteSpatialCovariance.lean) obtains $D=C/p$ in the preceding convolution theorem and verifies the covariance identity after applying the heat operators. The result `Kernels.T4_exp` retains exponential decay before the passage to arbitrary inverse powers.

This is a separate verification of (T4). The proof of (P) uses the direct estimates on coefficient matrices above.

### Spatial differences and time derivatives of the heat kernel

Let $H_l(u)$ be the counting measure kernel for a signed difference word $l$ followed by the heat evolution. Write $j=|l|$ and let $b$ count physical time derivatives. The theorem [`SpatialHeat.uniform_heat_kernel`](../KSRefinement/HeatKernelDecay.lean) proves the pointwise bound after (T4). For any fixed $j,b,m$ it gives
$$
 \left|\partial_u^b H_l(u)(x,y)\right|
 \le C_{j,b,m} U^{-j-2b}(t/U)^2 (1+d(x,y)/U)^{-m-4},
 \qquad 0\le u\le1.
$$
The constant is uniform in the mesh, word, sites and time. Time derivatives are taken on the real line, including at zero.

[HeatWeightedRows](../KSRefinement/HeatWeightedRows.lean) uses the triangle inequality to compose matrices with exponential row bounds. Translation invariance transfers each bound to columns. [HeatWeightedWord](../KSRefinement/HeatWeightedWord.lean) splits the time in half for each additional spatial difference. In the final product [HeatWeightedEntry](../KSRefinement/HeatWeightedEntry.lean) places the exponential weight on the longer of the two displacements and uses the maximum entry estimate on the other factor. [HeatPointwise](../KSRefinement/HeatPointwise.lean) obtains exponential decay $\exp(-d/(4U))$.

[HeatIterated](../KSRefinement/HeatIterated.lean) identifies each time derivative with an application of the discrete Laplacian, both for operators and for their entries. Each application costs two spatial differences in [HeatMixedBounds](../KSRefinement/HeatMixedBounds.lean). [`Route.uniform_T4_mixed`](../KSRefinement/RouteMixedT4.lean) applies the result to each factor in (T4), replacing $U^{-2j}$ by $U^{-2(j+2b)}$ for all $j,b\ge0$. It differentiates at fixed normal variables before taking the covariance.

### Covariance of the quadratic reconstruction

[RoutePairCovariance](../KSRefinement/RoutePairCovariance.lean) proves `Route.uniform_pair_decay` for the quadratic shell contribution immediately following (T4). Fix the generation scale $r$, the two input scales $p\ge q\ge r$ and the output mesh $t\le r$. Let $J_{r,p,q}$ denote this ordered contribution including its prolongation to $t$. For any pair of on-site component readouts,
$$
 \left|\operatorname{Cov}\big(J_{r,p,q}^e(x),J_{r,p,q}^f(y)\big)\right|
 \le C\,\frac{r^2}{pq}\exp\!\left(-c\,d(x,y)/p\right).
$$
The theorem needs only $p\ge r$. An input finer than $r$ contributes zero. A single pair of constants works for all periods, histories of scales and spatial sites at fixed regular interaction and positive coupling.

* [QuadraticWick](../KSRefinement/QuadraticWick.lean) uses the [adapted Gaussian integration by parts and Wick recursion](ExternalSources.md) for two quadratic forms on the same normal vector. For coefficient matrices $A,B$, twice the covariance is the sum of $(A_{ij}+A_{ji})(B_{ij}+B_{ji})$ over ordered pairs. The internal pairing cancels with the product of expectations. [RouteWickPair](../KSRefinement/RouteWickPair.lean) applies this on the unrestricted history.
* [RouteInputProfile](../KSRefinement/RouteInputProfile.lean) locates the decay center of a fresh coordinate or a Gaussian background coordinate. [RoutePairProfile](../KSRefinement/RoutePairProfile.lean) uses it in both orders of the bilinear response. For distinct shells the projections kill at least one of the orders. For identical shells either argument can carry the spatial weight by [SpatialInputProfile](../KSRefinement/SpatialInputProfile.lean) and [SpatialPairResponse](../KSRefinement/SpatialPairResponse.lean).
* [SpatialLargerScale](../KSRefinement/SpatialLargerScale.lean) controls prolongation when the decay length exceeds the input mesh. [RoutePairLocalization](../KSRefinement/RoutePairLocalization.lean) bounds the symmetrized column and absolute row by constants times $r/\sqrt{pq}$. The same separation argument as for the linear shell then gives the covariance estimate.

[RouteCovarianceSum](../KSRefinement/RouteCovarianceSum.lean) verifies integrability before exchanging finite sums and Gaussian integrals. [RoutePairHeat](../KSRefinement/RoutePairHeat.lean) proves exponential covariance decay after heat smoothing. With the color invariance of the interaction, the mean vanishes and [`Route.uniform_pair_rms`](../KSRefinement/RoutePairRMS.lean) gives
$$
 \left(\mathbb E\left|\partial_u^b H_l(u)J_{r,p,q}^e(x)\right|^2\right)^{1/2}
 \le C_{j,b} U^{-j-2b}\frac{r}{\sqrt{pq}}\min(1,p/U).
$$
This uses the physical response with its factor of one half and includes the case of coincident input scales.

### Summing the quadratic reconstruction

Write $H_l(u)$ for the heat operator followed by $d$ signed lattice differences, $U=\sqrt{u+t^2}$, and $J_r$ for the sum over both input scales at a fixed generation scale $r$. Under the color symmetry of the physical trajectory, [RouteQuadraticRMS](../KSRefinement/RouteQuadraticRMS.lean) proves the following bounds at each site for $0\le u\le1$ and integers $m\ge 1$.
$$
\begin{aligned}
 \|\partial_u^b H_l(u)J_r\|_{2m}
 &\le C_{d,b}m U^{-d-2b}\min(1,\sqrt{r/U}),\\
 \left\|\partial_u^b H_l(u)\sum_r J_r\right\|_{2m}
 &\le C_{d,b}m U^{-d-2b}\big(1+\max(0,\log(1/U))\big).
\end{aligned}
$$
The same constant works for all moments, routes, volumes and levels. Taking $m=1$ gives the root-mean-square estimates. These bounds use the unrestricted joint law. The probability of the event on which a sampled history follows the reconstruction enters separately.

[HeatDerivativeKernel](../KSRefinement/HeatDerivativeKernel.lean) identifies the differentiated kernels. [RouteQuadraticScale](../KSRefinement/RouteQuadraticScale.lean) uses the spatial averaging gain for each ordered pair before summing over its inputs. [RouteQuadraticLog](../KSRefinement/RouteQuadraticLog.lean) also treats a partial band of scales below a spacing $a$, with $1+\max(0,\log(a/U))$ in place of the last factor. To recover a logarithm uniformly down to $u=0$, [RouteLogSeries](../KSRefinement/RouteLogSeries.lean) bounds the geometric sum by $1+1/(\eta\log 2)$ and takes $\eta=1/(2+2\max(0,\log(a/U)))$. Then $(a/U)^\eta\le e$.

## Controlling all sites and times

[MaximalPlane](../KSRefinement/MaximalPlane.lean) and [MaximalTime](../KSRefinement/MaximalTime.lean) provide a direct alternative to the nets in §8. Write $k=2m>0$. If the $k$-th absolute moments at every site of $f,U D_0f,U D_1f,U^2D_0D_1f$ are at most $B$ for $0<U\le2$, the moment of the spatial maximum is at most
$$
  ((2+2k)/U)^2 B .
$$
The proof telescopes powers around each periodic row. In time, let $A$ and $D$ be the maxima of the absolute values of a differentiable family and its derivative over a common index set. If the $k$-th moments of $U^p A$ and $U^{p+2}D$ are each at most $B U^2$ throughout $0\le u\le1$, then the moment of $\max_u U^p A$ is at most $(4+4k)B$ for $0\le p\le4$. Here $U=\sqrt{u+t^2}$. The theorem states the continuity and attainment requirements explicitly. It applies the fundamental theorem of calculus to each indexed path and checks integrability before exchanging the probability and time integrals.

The next estimates supply the pointwise bounds at the derivative orders required by these two maximal inequalities.

## Uniform heat estimates on the actual normal history

[MaximalEvolution](../KSRefinement/MaximalEvolution.lean) and [MaximalConstants](../KSRefinement/MaximalConstants.lean) combine the spatial and temporal estimates. For the value and one signed difference, the spatial maximum uses up to two additional differences and the time derivative uses two more. Thus the pointwise estimates through order five suffice. At even order $2m$ with $m\ge300$, the cost of the maxima after taking the root is bounded by a universal constant and a loss of $U^{-1/100}$.

[HeatUniformBands](../KSRefinement/HeatUniformBands.lean) proves the following bounds for each fixed spatial readout and $d=0,1$ on the physical joint normal law. Each row has one measurable exceptional set of probability at most $5e^{-m}$ for all sites, signed directions and $0\le u\le1$. Here $P$ is the mesh at the retained level. The explicit constants depend on the reconstruction estimates and, in the last row, on $\eta$.

| Input to the differentiated heat evolution | Uniform bound |
| --- | --- |
| Full Gaussian field | $C m U^{-0.51-d}$ |
| Linear band below $P$ | $C m P^{1/2} U^{-1.01-d}$ |
| Quadratic band below $P$ | $C_\eta m P^\eta U^{-\eta-0.01-d}$ for $0<\eta\le1/2$ |

The quadratic result assumes color invariance of the interactions, as in the physical trajectory. Taking $\eta=1/50$ gives the reconstruction exponent $0.03$ and taking $\eta=1/2$ gives the cutoff estimate. These bounds concern the polynomial terms of the field split. The deterministic remainder and the comparison of the retained fields still have to be included in the flow estimates.

## Two heat times and the bracket

[HeatUniformBracket](../KSRefinement/HeatUniformBracket.lean) now proves the estimate for each ordered product of Gaussian readouts of distinct colors with one signed spatial difference on either factor. The two offsets may be chosen independently. For $m\ge300$, outside one measurable set of probability at most $11e^{-m}$, the estimate holds for every site and both times $u,v\in[0,1]$,
$$
 U^{2.06}\left\|P_v\left[(\nabla^{d_1}P_u Z_1)(\nabla^{d_2}P_u Z_2)\right]\right\|_\infty
 \le (C_1m^2+C_2m)\min(1,(U/V)^{2/5}),\qquad d_1+d_2=1 .
$$
Here $V=\sqrt{v+t^2}$. [DoubleSlack](../KSRefinement/DoubleSlack.lean) checks that the weighted moments with weight $U^{1.66}V^{0.4}$ pay for the spatial maximum at scale $V$ and one derivative in each time. [DoubleTime](../KSRefinement/DoubleTime.lean) then takes the two interval maxima in succession. Heat contraction and the one-field estimates give the other branch of the minimum.

This proves the probabilistic input for a fixed quadratic stencil term. Identifying and summing the terms in the gauge-adjusted Wilson vector field, controlling the other terms and comparing the two flows are separate tasks.

## Heat estimates for the controlled physical reconstruction

[HeatCorrection](../KSRefinement/HeatCorrection.lean) adds the propagated terminal field and the deterministic residual to the quadratic band. The correction to the Gaussian field is bounded by $D_* U^{-0.03-d}$ for $d=0,1$. The constant $D_*$ is explicit in the terminal data and the residual cost. The same exceptional set works for **all** reconstructions satisfying the two bounds in (T3).

[HeatPhysicalProduct](../KSRefinement/HeatPhysicalProduct.lean) proves the termwise form of (T1). For fixed readouts $e,f$ of distinct colors and one signed difference on either factor, the failure probability is at most $31e^{-m}$. For both full fields the value and gradient estimates have exponent $0.51+d$. Their heat-averaged product with the indicated difference is bounded by
$$
 B_* U^{-2.06}\min(1,(U/V)^{2/5}) + E_* U^{-1.54}.
$$
The second term comes from [subtracting the pure Gaussian product](../KSRefinement/HeatMixedControl.lean). The constants are explicit in the Lean theorem.

[HeatPhysicalCut](../KSRefinement/HeatPhysicalCut.lean) estimates the heat evolution of the difference from the prolonged retained field. With failure probability at most $10e^{-m}$ for one fixed readout and retained level, it is bounded by
$$
 C_1m\sqrt{P}\,U^{-1.01}+C_2m\sqrt{P}\,U^{-0.51}
 + C_3 S^{-12/5}P^{0.47},
$$
where $P$ is the retained mesh and $S$ the terminal mesh. This is the contribution below the cut to (T2). The next sections compare the retained fields and complete (T2).

## Comparing the two heat evolutions

[HeatComparison](../KSRefinement/HeatComparison.lean) proves the second estimate of (H4) for every nonnegative time and every integer mesh ratio. Let $b=1/M$, $h=1/N$ with $N=Mm$, and let $I$ sample every $m$-th point in each direction. If all signed first differences of $f$ divided by $h$ have norm at most $L$, then
$$
 \|I P_h(t)f-P_b(t)If\|_\infty\le C b L.
$$
The constant is independent of $N,M,m,t$. The nearby-data version adds $\|If-g\|_\infty$ for arbitrary coarse data $g$.

[StrideAverage](../KSRefinement/StrideAverage.lean) pairs opposite translations in the triangular average of the fine second differences. [StrideEvolution](../KSRefinement/StrideEvolution.lean) bounds the generator discrepancy after heat evolution by both $C L/U$ and $C b^2 L/U^3$ with $U=\sqrt{u+h^2}$. [HeatBarrier](../KSRefinement/HeatBarrier.lean) integrates the two bounds together by comparing the norm of the change along $P_b(t-u)I P_h(u) f$ with a multiple of $bU/(b+U)$.

## The contribution of retained interpolation

[BlockSampling](../KSRefinement/BlockSampling.lean) shows that an average of the prolonged field returns the input exactly. It also bounds the distance from that average to the aligned sample by seven times the block side count times a bound on the individual lattice increments. [LevelLipschitz](../KSRefinement/LevelLipschitz.lean) supplies these increments by applying the proved first-difference estimate to the physical interpolation.

For a given field $v$ on mesh $P$ and any finer meshes $h\le b\le P$ in the same tower, [LevelRestriction](../KSRefinement/LevelRestriction.lean) proves for each time-zero spatial component
$$
 \|I P_h(t)T_{h,P}v-P_b(t)T_{b,P}v\|_\infty
 \le C\,\|v\|_\infty\, b/P
$$
for every $t\ge0$. The constant depends only on the schedule. This estimate needs a bound on the actual field at $P$ to complete the retained part of (T2).

## The full common-time estimate (T2)

[MatchUniform](../KSRefinement/MatchUniform.lean) proves `Tile.Route.match_uniform_power` on the joint normal history, assuming the uniform kernel estimates and interaction color symmetry supplied by the physical construction. Let $S$ be the terminal spacing, $h\le b$ the two comparison spacings, and $z=-\log S$. Assume $3z\le-\log b$ and $z$ above the explicit threshold for the coordinate tails. For fixed initial and residual bounds $D,C\ge0$, the failure probability for the six time-zero spatial components together is at most $121\exp(-S^{-1/200})$. Off the exceptional set, every controlled reconstruction satisfies
$$
 \|L_b(b^{1/10})-I_b L_h(b^{1/10})\|_\infty
 \le C_* S^{-12/5}\, b^{149/1000}.
$$
The displayed power of $b$ implies the manuscript's $9/100$ bound since $0<b\le1$. The Lean theorem gives $C_*$ explicitly as `Kernels.matchCap`.

[RetainedScale](../KSRefinement/RetainedScale.lean) finds a retained mesh $b^{2/5}\le P\le 2^k b^{2/5}$ even when a group is shorter than usual. [RetainedSums](../KSRefinement/RetainedSums.lean) gives a crude estimate on the entire spacetime field there. Combined with the interpolation estimate, the retained error has mesh factor $b P^{-301/200}$. [RetainedDecay](../KSRefinement/RetainedDecay.lean) checks the powers in all four terms. [MatchEvent](../KSRefinement/MatchEvent.lean) uses the same normal draw on both grids and selects the moment parameter $m=300+\lceil S^{-1/200}\rceil$. No independence between the two comparison errors is assumed.

## Reduction to the deterministic Wilson comparison

[SpatialRefinementCriterion](../KSRefinement/SpatialRefinementCriterion.lean) proves `PhysicalParameters.refinement_of_spatial`. Given a countable physical Hilbert basis at every level, it suffices to exhibit a finite family of quadratic terms with uniformly bounded coefficient sum and prove [SpatialFlow.Comparison](../KSRefinement/SpatialComparison.lean) for that choice. This is a statement entirely on spatial tori, without shell or probability hypotheses. Its conclusion is the upper estimate in (H2) at $\delta=b^{1/10}$ for pairs satisfying the heat and mismatch bounds. The time-zero links of the actual observables are definitionally the exponentials of the mesh times these spatial fields, as checked by `Route.sample_links`.

[SpatialStencil](../KSRefinement/SpatialStencil.lean) permits a finite sum of shifted scalar components multiplied by shifted signed first differences. The two colors in each product must be distinct. Denote the term index set by $I$ and suppose that for each output component the sum of absolute weights is at most $B$, uniformly in the grid. Offsets may depend on the grid. With the hypotheses on the terminal spacing and the two grids from (T2), [StencilPair](../KSRefinement/StencilPair.lean) proves `Tile.Route.pair_data_uniform` with failure probability at most
$$
 \big[121+2(60+31|I|)\big]\exp(-S^{-1/200}).
$$
The good event is independent of the choice of controlled reconstruction. With $M=\mathrm{dataCost}(D,C,B) S^{-12/5}\ge1$, both fields are [prepared](../KSRefinement/SpatialPrepared.lean). For each mesh $r$, $L_r(u)=P_r(u)A_r$, $s=u+r^2$, $t=v+r^2$ and $0\le u,v\le1$, the bounds include
$$
\begin{aligned}
\|L_r(u)\|_\infty &\le 2M s^{-0.265},\\
\|\nabla_r L_r(u)\|_\infty &\le 2M s^{-0.765},\\
\|P_r(v)Q_r(L_r(u))\|_\infty
 &\le M^2\big[s^{-1.03}\min(1,(s/t)^{0.2}) + s^{-0.82}\big].
\end{aligned}
$$
These imply (H1) with $2M$ and give the quadratic hypothesis used in the [Picard estimates](../KSRefinement/Flow.lean). The mismatch is at most $M b^{149/1000}$ on this same event. [StencilCost](../KSRefinement/StencilCost.lean) gives the common size bound, and [StencilEvent](../KSRefinement/StencilEvent.lean) uses the distinct-color product theorem to control every term. No assumption of centering a nonlinear correction is necessary.

[WilsonStencil](../KSRefinement/WilsonStencil.lean) gives the finite family used for the lattice Wilson vector field. Its [derivation from the quadratic term](WilsonFlow.md#the-quadratic-wilson-stencil) proves the color separation and uniform coefficient bound. [WilsonSpatialEstimate](../KSRefinement/WilsonSpatialEstimate.lean) proves the deterministic nonlinear comparison for this family. Applying the criterion yields [the physical spatial refinement theorem](../KSRefinement/PhysicalSpatialRefinement.lean).

## Two different Euclidean slices

[Section 11.3](../paper/sections/11-euclidean.tex#L41) uses [the slice estimates at an arbitrary time offset](../KSRefinement/RealTime/Slice.lean). A union bound controls two readouts of the same normal draws. [Time differences of the retained field](../KSRefinement/RealTime/TimeStep.lean) are estimated in one spacetime gauge. [The resulting comparison](../KSRefinement/RealTime/TimePair.lean) puts both fine readouts against the same coarse slice at time zero. This is the input to the Wilson estimate for [short Euclidean increments](RealTime.md#time-regularity).
