# Lattice Wilson flow

The [deterministic comparison](Slice.md#reduction-to-the-deterministic-wilson-comparison) concerns the solution of the lattice equation at fixed positive times. This guide records the direct lattice estimates. They apply to the choice of positive heat speed in [Energy](../KSRefinement/Energy.lean). Write $a$ for the physical spacing. Measuring lengths in units of $L$ replaces $a$ by $1/N$ for a grid with $N$ sites per side and replaces physical time by time divided by $L^2$.

## Wilson gradient and plaquette equation

For the two outgoing links $U_0(x),U_1(x)$ put
$$
 P(x) = U_0(x)U_1(x+e_0)\big(U_1(x)U_0(x+e_1)\big)^*,\qquad F(x)=\operatorname{Im}P(x).
$$
Here $F$ denotes the dimensionless flux. Write $T_i Z(x)=U_i(x)Z(x+e_i)U_i(x)^*$ and $T_{-i}=T_i^{-1}$, where the minus sign indicates the reverse direction. All four factors in the plaquette are varied, including any repeated links. [WilsonCell](../KSRefinement/WilsonCell.lean) identifies its real part with the inner product of the two paths. [WilsonForce](../KSRefinement/WilsonForce.lean) computes the ambient gradient and its tangent projection. The Casimir factor $1/4$ cancels the factor $4$ in the equation.

[WilsonFlux](../KSRefinement/WilsonFlux.lean) and [WilsonMotion](../KSRefinement/WilsonMotion.lean) give the two link velocities
$$
 a^2 U'_0(x)=(T_{-1}F-F)(x)U_0(x),\qquad
 a^2 U'_1(x)=(F-T_{-0}F)(x)U_1(x).
$$
The order of multiplication matters. [Motion.square](../KSRefinement/WilsonPlaquette.lean) proves the exact identity
$$
 a^2 P'=(T_{-1}F+T_0F-2F)P+P(T_{-0}F+T_1F-2F).
$$

## Maximum principle

[WilsonHeat.wilson_curvature](../KSRefinement/WilsonMaximum.lean) proves that every solution of the original equation with $\max_x|P(x,0)-1|\le K\le1$ satisfies $\max_x|P(x,t)-1|\le K$ for every $t\ge0$. Thus a bound $C a^2$ on the initial plaquette chord persists as long as $C a^2\le1$. The time interval can start at any chosen point of a trajectory.

For unit quaternions, $|P-1|^2=2(1-\operatorname{Re}P)$. At a maximum of this loss in the closed hemisphere $\operatorname{Re}P\ge0$, the flux has maximum norm as well. [WilsonPeak](../KSRefinement/WilsonPeak.lean) checks the sign of all four inner products in the real part of the equation using the invariance of the norm under transport. [FiniteBarrier](../KSRefinement/FiniteBarrier.lean) proves a differential inequality for finite maxima and excludes a first exit from the hemisphere.

These results control curvature itself. The spatial difference bounds are proved below. The short-time comparison of the gauge-fixed trajectories and the long-time comparison across grids are separate steps.

## Covariant differences

Write $n$ for the number of sites per side and $G=n^2(P-1)$ for the full quaternion curvature in spatial units. The imaginary part $Z$ obeys the exact relation
$$
 Z=G+\frac{1}{2n^2}GG^*.
$$
[CovariantSource](../KSRefinement/CovariantSource.lean) uses this identity to express the curvature equation in the form $\partial_t G=\Delta_U G+E$, where $\Delta_U=n^2\sum_i(T_i+T_{-i}-2)$ and
$$
 E=\tfrac12\sum_i(T_i+T_{-i}-2)(GG^*)
   +(T_{-1}Z+T_0 Z-2Z)G+G(T_{-0}Z+T_1 Z-2Z).
$$
Here $t$ denotes time in spatial units. [Motion.heat](../KSRefinement/CurvatureEquation.lean) checks this formula along the actual link equation with coefficient $n^2$.

Let $D_i=n(T_i-1)$, $D_{-i}=n(T_{-i}-1)$ and $C_{ij}=n^2[T_i,T_j]$. The elementary square gives
$$
 C_{01}X=G(T_1T_0X)-(T_0T_1X)G .
$$
[CovariantCommute](../KSRefinement/CovariantCommute.lean) and [CovariantLaplacian](../KSRefinement/CovariantLaplacian.lean) prove the paired identity
$$
 [D_i,\Delta_U]X=-\sum_j \big[D_{-j}(C_{ij}X)+T_{-j}C_{ij}(D_{-j}X)\big].
$$
This cancellation removes the unpaired factor $n$. [HeatAt.plus_deriv](../KSRefinement/CurvatureDerivative.lean) treats the changing links too. If $\partial_t X=\Delta_U X+Y$, then
$$
 (\partial_t-\Delta_U)D_i X =
 D_iY+[D_i,\Delta_U]X+[V_i,T_iX],\qquad V_i=n\,U_i' U_i^* .
$$
These are exact identities at finite spacing. The estimates below control the forcing and the evolution of the differentiated solutions.

## Differentiated forcing estimates

Let $Y_0=E$ and let $Y_i,Y_{ij}$ denote the forcing terms after applying the differentiated identity once and twice, in that order. Suppose $K,L,J$ bound the supremum norms of $G$, all $D_iG$ and all $D_jD_iG$, respectively. [CovariantEstimates](../KSRefinement/CovariantEstimates.lean) proves
$$
\begin{aligned}
 \|Y_0\| &\le 12K^2,\\
 \|Y_i\| &\le 28K^3+38KL,\\
 \|Y_{ij}\| &\le 44L^2+244K^2L+268K^4+46KJ .
\end{aligned}
$$
The first two inequalities require only the bounds occurring on their right sides. [CovariantBounds](../KSRefinement/CovariantBounds.lean) and [CovariantSecond](../KSRefinement/CovariantSecond.lean) give product and shift rules through the necessary orders. [CovariantRemainder](../KSRefinement/CovariantRemainder.lean) controls the real part correction and the two ordered products separately. No coefficient grows with $n$.

## Positive-time curvature regularity

[WilsonHeat.Evolves.smooth](../KSRefinement/WilsonSmoothing.lean) applies to the actual temporal-gauge equation at speed $n^2$. Suppose $\|G(a)\|_\infty\le K\le n^2$. Choose a window length $r$ with
$$
0<r\le1,\qquad (2+4(46K)^2)r\le\tfrac12.
$$
Put $H(A,B,S)=2(1+A^2+2AB+4S^2)$ and
$$
 L=\frac{H(K,12K^2,28K^3)}r,\qquad
 J=\frac{H(L,28K^3+38KL,44L^2+244K^2L+268K^4)}r.
$$
For all $t\ge a+2r$, the curvature and its first two covariant differences are bounded by $K,L,J$, respectively. These bounds are polynomial in $K$ and $1/r$ and hold for arbitrarily long elapsed time. The first difference bound already holds for $t\ge a+r$.

[CovariantDissipation](../KSRefinement/CovariantDissipation.lean) proves the squared-norm identity one axis at a time. [CovariantBernstein](../KSRefinement/CovariantBernstein.lean) uses the local energy
$$
 w(x,t)=|X(x,t)|^2+(t-a)\sum_i|D_iX(x,t)|^2.
$$
The negative squares from the scalar heat equation for $|X|^2$ absorb the derivative of $t-a$. For a finite family of sections with norms bounded by $A$, forcing bounded by $B$ and differentiated forcing bounded by $S+C\max\|D_i X\|_\infty$, [CovariantEnvelope](../KSRefinement/CovariantEnvelope.lean) gives $w'\le 2AB+4S^2+(2+4C^2)w$ at a maximum over the whole family and grid. [CovariantSmoothing](../KSRefinement/CovariantSmoothing.lean) controls this maximum on a short interval. [CurvatureSmoothing](../KSRefinement/CurvatureSmoothing.lean) applies the result first to $G$ and then simultaneously to its two first differences.

This proves the curvature regularity estimates needed in a direct lattice approach to long-time propagation. Transferring the estimates to the gauge and comparison used for (P) requires further work.

## Ordinary first differences of the physical links

[WilsonHeat.physical_regularity](../KSRefinement/WilsonRegularity.lean) specializes the estimates to the Wilson flow in the definition of the thermal trace. [WilsonPhysicalTime](../KSRefinement/WilsonPhysicalTime.lean) checks the time change $t_{\rm physical}=L_{\rm physical}^2 t$. The gauge for measuring initial curvature may differ from the gauge fixed at the start of the interval of comparison.

Write $h=1/n$. At time $s\ge a+2r$ suppose that the chord to the identity is at most $hA$ and the chords between parallel links at adjacent sites are at most $h^2 B$. Use the same vertex gauge at every time in $[s,s+T]$. With the curvature bounds $K,L,J$ above, [WilsonLinkBounds](../KSRefinement/WilsonLinkBounds.lean) proves that these chord bounds hold throughout the interval with
$$
 A'=A+LT,\qquad B'=B+(J+2KL+2A'L)T.
$$
[WilsonVelocity](../KSRefinement/WilsonVelocity.lean) expresses the link derivatives using the covariant first differences and bounds their ordinary variation. [WilsonDistance](../KSRefinement/WilsonDistance.lean) differentiates the relative transport of two links. This gives the distance estimate directly from the difference of their angular velocities.

## Blocking the fine trajectory

For $n=M m$, [WilsonBlocking](../KSRefinement/WilsonBlocking.lean) takes the ordered product of $m$ fine links along each aligned coarse edge. The four sides of a rectangle agree exactly after subdivision, including repeated traversals of the torus. [WilsonBlockSlope](../KSRefinement/WilsonBlockSlope.lean) proves that length and slope bounds with constants $A,B$ pass to these products with the same constants at the new spacing $b=1/M$.

[WilsonSideVelocity](../KSRefinement/WilsonSideVelocity.lean) differentiates the product and writes the result as a sum of parallel-transported velocities. With $V_i=n\,U_i'U_i^*$ as above and $W_i$ a blocked link starting at the fine vertex $x$, [WilsonBlockVelocity](../KSRefinement/WilsonBlockVelocity.lean) gives
$$
 \|W_i' W_i^*- b V_i(x)\|\le b^2(J+2KL).
$$
The coarse stencil on the same products is treated below.

## Rectangular curvature average

[WilsonRectangleSplit](../KSRefinement/WilsonRectangleSplit.lean) proves that extending a rectangle to the right multiplies its holonomy on the left by the transported strip holonomy. Extending it upward multiplies on the right. [WilsonDeviation](../KSRefinement/WilsonDeviation.lean) controls the error from adding the corresponding quaternion increments. It uses unitarity to add the chord costs and charges their product to the quadratic remainder.

[WilsonHeat.block_normalized](../KSRefinement/WilsonRectangleSum.lean) gives an estimate at every aligned vertex $x$ of the coarse lattice. For $n=M m$, $b=1/M$ and $\|G\|\le K$, let $G_b$ denote the normalized curvature of the blocked links. Then
$$
 \left|G_b(x)-\frac{1}{m^2}\sum_{p,q=0}^{m-1}T_0^p T_1^q G(x)\right|
 \le b^2 K^2.
$$
The sum uses transport along the horizontal segment followed by the vertical one. The estimate allows arbitrary integer ratios and wrap-around.

## Consistency on the coarse lattice

[WilsonHeat.Evolves.consistency](../KSRefinement/WilsonConsistency.lean) proves a direct lattice version of the consistency estimate needed for long-time propagation. Under the initial curvature and waiting-time hypotheses above, the blocked fine path $W$ satisfies
$$
 \left|W_i'-b\,V_{b,i}(W)W_i\right|
 \le b^2(2K^2+12J+2KL).
$$
Here $V_{b,i}(W)$ is the velocity in physical connection units computed from the coarse Wilson force at the blocked links. This gives an $O(b)$ error after dividing by the coarse link length. No continuum solution is used.

[WilsonWalkExpansion](../KSRefinement/WilsonWalkExpansion.lean) expands a transported section along two and three successive coordinate segments. Subtracting these expansions cancels the first-order terms from the two common segments. [WilsonTileAverage](../KSRefinement/WilsonTileAverage.lean) sums the bound, and [WilsonRestriction](../KSRefinement/WilsonRestriction.lean) proves that the coarse forward and backward differences of normalized curvature agree with the restricted fine differences to within $b(2K^2+9J)$ and $b(2K^2+11J)$, respectively. Taking imaginary parts and using the blocked-side estimate gives the stated defect.

## Divergence gauge in physical logarithms

[WilsonPatch](../KSRefinement/WilsonPatch.lean) defines a single smooth scalar function $F_o$ of the dimensionless logarithms on a fixed neighborhood, for each oriented color $o$. Each input is read at $x+e_i-e_j$ where either step may be omitted. This convention also covers coinciding sites. [Local.rate_apply](../KSRefinement/WilsonLogLaw.lean) computes $h^{-3} F_o(h A)$ from the exact Wilson velocity with the two endpoint terms of the divergence gauge. The function uses the ambient differential of the cutoff logarithm at the exponential of the central link.

[WilsonLinearization](../KSRefinement/WilsonLinearization.lean) differentiates this function at zero. The moving transports multiply fluxes which vanish there. The derivative of the log differential multiplies a vanishing velocity. What remains is the curl contribution and the difference of the endpoint divergences. [Local.laplace_apply](../KSRefinement/WilsonLogLaw.lean) checks the cancellation of all mixed terms and gives exactly $\Delta_h$ with speed one.

## The quadratic Wilson stencil

The finite family [Local.stencil](../KSRefinement/WilsonStencil.lean) represents the Taylor coefficient of the actual gauge-fixed field at every mesh. The same finite index type and real weights work on all grids. Its coefficient mass is a finite number independent of the number of sites.

* [WilsonPatchSpin](../KSRefinement/WilsonPatchSpin.lean) proves that a half turn about an axis different from the output color negates that scalar output. For two input coordinates of the same color the two signs multiply to one. Differentiation twice therefore gives [zero coefficient](../KSRefinement/WilsonCoefficients.lean) even if the inputs are at different sites.
* [WilsonPatchConstant](../KSRefinement/WilsonPatchConstant.lean) proves that the entire quadratic term vanishes on spatially constant arrays. The divergence vanishes identically, and the flux has zero derivative. The transported flux minus the original flux, divided by the square of the ray parameter, tends to zero. The second-order Taylor formula identifies the coefficient.
* [WilsonTelescope](../KSRefinement/WilsonTelescope.lean) subtracts the central constant-array value and writes each resulting increment as at most two directed steps. The factor $h^{-1}$ left after the quadratic scaling supplies the difference denominator. [Local.stencil_scaled](../KSRefinement/WilsonStencil.lean) verifies the resulting identity.

This supplies the stencil required by the [deterministic criterion](../KSRefinement/SpatialRefinementCriterion.lean). The gauge construction and the early single-grid estimates follow below.

## Uniform local estimates

[Local.rate_split](../KSRefinement/WilsonResidual.lean) gives $\Delta_h A + Q_h(A)+R_h(A)$ for the local vector field. [TaylorFourth](../KSRefinement/TaylorFourth.lean) bounds the variation of the residual after degree two and its error after degree three. A compact ball in the single patch space yields a constant $C$ independent of the mesh. In particular, when $h\|A\|\le 1$,
$$
 \|R_h(A)\|\le C\|A\|^3,\qquad
 |R_h(A)_o(x)-T_o(A|_x)|\le hC\|A\|^4,
$$
with $T_o$ the homogeneous cubic on the patch sampled at $x$.

[WilsonNonlinear](../KSRefinement/WilsonNonlinear.lean) proves the gauge-fixed estimates in (H3). Write $S$ for the stencil mass, $N_h=Q_h+R_h$, and let both field norms be at most $A$ with $h A\le 1$. If $\|\nabla_h g\|\le B$ and $\|\nabla_h(f-g)\|\le E$, then
$$
 \|N_h(f)-N_h(g)\|\le S(AE+B\|f-g\|)+ C A^2\|f-g\|.
$$
The proof also bounds $N_h(f)-Q_h(g)$ for the early Picard argument and $\nabla_h N_h(f)$ in terms of the first two differences. These are estimates on the local formula. Using the formula along a gauge transformation requires chart validity for the transformed links.

## A time-dependent vertex gauge

[DrivenODE](../KSRefinement/DrivenODE.lean) and [DrivenGauge](../KSRefinement/DrivenGauge.lean) solve a gauge ODE on a finite interval with a continuous input path. A cutoff in the joint parameter and state space gives global bounds for this finite problem. Each quaternion remains on the unit sphere, so the cutoff is identically one there.

[WilsonMovingGauge](../KSRefinement/WilsonMovingGauge.lean) differentiates the vertex action on both ends of a physical Wilson link. [Local.framed_exists](../KSRefinement/WilsonGaugePath.lean) constructs a gauge starting at the identity with generator given by the divergence of $A-X$. Here $A$ is the physical log of the gauged path and $X$ is any continuous reference field. Each closed trace stays unchanged by the pointwise holonomy transformation.

[Framed.inside](../KSRefinement/WilsonLogChart.lean) proves chart persistence from initial link smallness and a bound $h\|A\|\le \rho$ on the preceding interval. [Framed.derivative](../KSRefinement/WilsonGaugeRate.lean) identifies the exact relative equation there. For $X=0$, [Framed.parabolic](../KSRefinement/WilsonGaugeRate.lean) gives $\partial_t A=\Delta_h A+N_h(A)$. The following single-grid argument proves the field bounds from prepared initial data.

## Starting from the heat tests

[SpatialDuhamel](../KSRefinement/SpatialDuhamel.lean) verifies variation of constants on each closed time interval. [SpatialPicard](../KSRefinement/SpatialPicard.lean) obtains the size and first differences of the quadratic Picard term $Y$ together with the later smoothing estimate (H8). Below $h^2$ the proof uses the mesh-regularized test directly, yielding $h^{0.06}\|Y(t)\|\le 2K^2$.

Choose $K$ above the fixed [local threshold](../KSRefinement/WilsonShortTime.lean), with the input satisfying the prepared bounds at $K$. Let $0<T\le 1$ with
$$
 K^{10} T^{1/5}\le1,\qquad K^{10} h^{1/5}\le1 .
$$
[Local.Initial.evolve](../KSRefinement/WilsonEarly.lean) gives a vertex gauge of the actual Wilson path on $[0,T]$ and a physical field $A$ which exponentiates to the gauged links. No bootstrap estimate is assumed. With $L=P_h(t)A^0$ and $Z=A-L-Y$, the verified conclusions for $0<t\le T$ include
$$
 \|A(t)\|\le K^2 t^{-0.265},\qquad
 \|\nabla_h A(t)\|\le K^2 t^{-0.765},\qquad
 \|Z(t)\|+\sqrt{t}\|D Z(t)\|\le K^9 t^{0.205}
$$
for every signed first difference $D$. The last estimate is (H6).

[WilsonBootstrap](../KSRefinement/WilsonBootstrap.lean) rules out the first time that $t^{0.03}(\|A-L\|+\sqrt{t}\|D(A-L)\|)+h^{0.06}\|A-L\|$ reaches $K^4$. Up to that time the log chart stays valid and [WilsonPicardError](../KSRefinement/WilsonPicardError.lean) bounds the forcing of $Z$ by $K^8 t^{-0.795}$. The gain of $0.205$ gives strict improvement at the proposed crossing.

## A two-derivative approach to the grid comparison

[Early.second](../KSRefinement/WilsonSecond.lean) proves the order-two estimate of (H7), $\|D_2D_1 A(t)\|\le K^5 t^{-1.265}$, for all signed steps. It restarts the equation at $t/2$ and puts one difference on the heat kernel. This gives $\|\nabla_h N_h(A(t))\|\le K^9t^{-1.53}$. Higher differences in the manuscript's version of (H7) have not been used here.

The comparison uses the mild equations. Put $R(t)=I_bP_h(t)-P_b(t)I_b$. For a coarse difference $D_b$ the corresponding [fine stride](../KSRefinement/SpatialStrideDerivative.lean) $D_*$ satisfies $D_b I_b=I_bD_*$. With $s=t/2$, [commutator_diff](../KSRefinement/HeatComparisonGradient.lean) gives
$$
 D_bR(t)f=R(s)P_h(s)D_* f+D_bP_b(s)R(s)f.
$$
Applying (H4) to each half gives $\|R(t)f\|+\sqrt t\|D_bR(t)f\|\le 25 C b\|\nabla_h f\|$. [convError_bound](../KSRefinement/HeatComparisonIntegral.lean) bounds the corresponding integrated error by $49 C b t$ times a uniform gradient bound on the source. This handles the linear heat mismatch directly without a pointwise consistency estimate for the Laplacian of the nonlinear solution.

## Nonlinear consistency at positive time

[WilsonPatchShift](../KSRefinement/WilsonPatchShift.lean) bounds the separation between the fine and coarse evaluations of a patch entry by $4b\|\nabla_h A\|$. For a differentiated entry it gives $5b\|\nabla_h^2 A\|$. The termwise estimate in [WilsonStencilComparison](../KSRefinement/WilsonStencilComparison.lean) then gives the defect of the quadratic term. [WilsonRemainderComparison](../KSRefinement/WilsonRemainderComparison.lean) separates the change of mesh in the residual from the change of its patch argument using the common cubic polynomial.

For every $b\le t\le T$, [Early.defect](../KSRefinement/WilsonNonlinearDefect.lean) proves
$$
 \|N_b(I_b A_h(t))-I_b N_h(A_h(t))\|\le K^{10} b\,t^{-1.53}.
$$
This is the nonlinear contribution in (H9). The differentiated heat comparison above takes care of the linear part in the time-integrated equation.

## Comparison through the first positive time

[Local.compare_start](../KSRefinement/WilsonTwoGrids.lean) uses the exact [PairData](../KSRefinement/StencilPair.lean) of the refinement criterion and the choice $\delta=b^{1/10}$. Take $K$ above the prepared data constant, the local threshold and the heat comparison constant. If $\delta\le T\le 1$ and $K^{10}T^{1/5}\le1$, the two original Wilson trajectories admit gauged log representatives on $[0,T]$. With $v=A_b-I_bA_h$, [Restart.control and Restart.H10](../KSRefinement/WilsonGapStability.lean) prove for each signed coarse difference $D_b$ and $\delta\le t\le T$ that
$$
 t^{1/5}\left(\|v(t)\|+\sqrt{t-\delta}\,\|D_b v(t)\|\right)
 \le K^{13}\delta^{17/100}.
$$
In particular this proves (H10) when $T$ is an inverse power of $K$. The proof is specialized to the restart used by the physical refinement criterion.

* [WilsonInitialGap](../KSRefinement/WilsonInitialGap.lean) uses the linear mismatch at $\delta$, the two separate Picard smoothing estimates and the (H6) errors. The sampled correction also uses the heat restriction estimate.
* [WilsonGapEquation](../KSRefinement/WilsonGapEquation.lean) subtracts the restarted mild equations exactly. [WilsonGapDefect](../KSRefinement/WilsonGapDefect.lean) integrates the consistency bounds, using $b=\delta^{10}$ to absorb the initial inverse powers of $\delta$.
* [WilsonGapResponse](../KSRefinement/WilsonGapResponse.lean) bounds the remaining nonlinear difference. [Flow.stability_bound](../KSRefinement/Flow.lean) and a first-crossing argument absorb its contribution with factor at most $1/4$.

The following estimates compare this field to the blocked reference and propagate the error through all the prescribed trace times.

## The relative equation at later times

[WilsonGeometry](../KSRefinement/WilsonGeometry.lean) bounds the exponential and the differential of the cutoff log on fixed compact balls. [WilsonLinkChart](../KSRefinement/WilsonLinkChart.lean) converts ordinary link differences to physical log estimates and bounds the physical divergence of a field by six times its first-difference bound.

Let $W$ be a reference satisfying the blocked equation with ambient error $b^2 C$, and write $X$ for its physical logs. [WilsonReference](../KSRefinement/WilsonReference.lean) passes the error through the differential of the log, giving at most $J b C$ with $J$ the fixed chart constant. While both paths lie in the chart, their log difference $v=A-X$ in the relative gauge satisfies a forced heat equation. [WilsonRelativeEstimate](../KSRefinement/WilsonRelativeEstimate.lean) shows that the extra term from the common reference divergence has norm at most $24J^2\|\nabla_b X\|\|v\|$. This leaves just the one first difference of $v$ already present in the nonlinear estimate.

## Late-time stability

[SpatialDuhamelWindow](../KSRefinement/SpatialDuhamelWindow.lean) proves the integral estimate on a shifted interval from a pointwise bound on derivative errors. The transported error is the derivative of a continuous path on the open interval. This gives strong measurability directly.

Assume both paths start in the chart and let $K$ dominate the geometry constants, reference size and slope, and coefficient of the $b^2$ defect. [WilsonWindow](../KSRefinement/WilsonWindow.lean) states these hypotheses precisely, including $2bK\le K^{-1}$. Restart the estimate at $d$ and bound $\|v(u)\|+\sqrt{u-d}\|\nabla_b v(u)\|$ by $L$ with $b\le L\le1$. [WilsonWindowSource](../KSRefinement/WilsonWindowSource.lean) then bounds the forcing by $K^5 L/\sqrt{u-d}$. On intervals of length at most $K^{-12}$, [WilsonWindowStep](../KSRefinement/WilsonWindowStep.lean) closes the estimate whenever $8\|v(d)\|\le L$. A first-crossing argument keeps the actual links in the chart.

[WilsonWindowIteration](../KSRefinement/WilsonWindowIteration.lean) and [WilsonWindowStability](../KSRefinement/WilsonWindowStability.lean) prove `Window.stability`. If the physical log discrepancy at time $a$ is at most $E\ge b$, let $G=\exp(8((T-a)K^{12}+1))$. For $GE\le1$ the actual coarse path admits a gauge in which every chordal link error is at most $b K G E$ throughout $[a,T]$. The proof uses at most $\lceil (T-a)K^{12}\rceil$ restarts independently of the mesh.

## From sampling to exact parallel transport

[WilsonSampleSide](../KSRefinement/WilsonSampleSide.lean) proves that the exponential of a sampled field on the coarse mesh is the exact power of the first fine link. Telescoping the straight path against this constant word costs at most $b^2 J B$ for log slope $B$ and chart constant $J$. Converting back to physical logarithms adds at most $bJ^2 B$ to the H10 discrepancy. The estimate holds for every positive integer refinement ratio.

[WilsonLinkCurvature](../KSRefinement/WilsonLinkCurvature.lean) gives $\|\mathrm{curv}(U)\|\le 2B+2A^2$ for short-link and link-slope constants $A,B$. The two translated corners each cost at most one first difference. The remaining commutator is quadratic in the distances of the two base links from the identity.

## Explicit time scales

Write $K\ge10000$ for the early bound. [WilsonCutTime](../KSRefinement/WilsonCutTime.lean) chooses $\tau=K^{-60}$. The early estimates on $[\tau/2,\tau]$ give physical log size and slope at most $K^{64}$, hence link constants at most $K^{66}$ and physical curvature at most $K^{140}$ at $\tau/2$. This is [WilsonCutRegularity](../KSRefinement/WilsonCutRegularity.lean).

[WilsonPower](../KSRefinement/WilsonPower.lean) and [WilsonRegularityCost](../KSRefinement/WilsonRegularityCost.lean) track all powers through the two covariant Bernstein estimates. Both smoothing windows of length $K^{-300}$ fit between $\tau/2$ and $\tau$. The quadratic rate restriction holds for this choice. The two covariant difference constants are at most $K^{1150}$ and $K^{4950}$. Up to a final time of at most $K$, the reference size, first difference and blocked defect all fit within the late bound $K^{6000}$ after conversion to log coordinates where needed.

## Physical comparison on aligned tori

[WilsonCutMesh](../KSRefinement/WilsonCutMesh.lean) and [WilsonCutWindow](../KSRefinement/WilsonCutWindow.lean) assemble every late-window hypothesis for the blocked fine path from the early solution. They require $\delta K^{12001}\le1$, where $\delta=b^{1/10}$ and $b$ is the coarse mesh. [WilsonCutGap](../KSRefinement/WilsonCutGap.lean) gives the starting bound $E=K^{80}\delta^{17/100}$, including the exact blocking correction.

[WilsonPhysicalComparison](../KSRefinement/WilsonPhysicalComparison.lean) proves `compare_physical` for any two aligned lattices, prepared data and actual Wilson evolutions. Given $\tau<T\le K$, put $G=\exp(8((T-\tau)(K^{6000})^{12}+1))$. If $GE\le1$, the coarse trajectory admits gauges giving per-link error at most $b K^{6000}GE$ against the exact blocks of the fine trajectory on $[\tau,T]$. A single fixed gauge suffices for the fine reference. All assumptions concerning spatial regularity, stability and consistency have been discharged in this result.

## Completing the deterministic estimate

[WilsonPhysicalLoops](../KSRefinement/WilsonPhysicalLoops.lean) takes the physical flow time of each rectangle divided by $L^2$ and uses exact blocking of its four sides. The link factor $(N2^j)^{-1}$ cancels the $2^j$ from the side lengths. The resulting estimate for the product uses twice the sum of initial perimeters divided by $N$.

[WilsonObservation](../KSRefinement/WilsonObservation.lean) chooses $C\ge1$ large enough for all fixed observation times and the perimeter factor. With $D$ the bound on the prepared data, set $K=C(1+D)$ and take the final rescaled time to be $K$. If $GE>1$, the normalized trace bound by one gives a difference at most two. In either case [WilsonInsertionBound](../KSRefinement/WilsonInsertionBound.lean) bounds the difference by
$$
 K^{6001}GE\ \le\ \exp(K^{1000000})\,\delta^{17/100}.
$$
[WilsonSpatialEstimate](../KSRefinement/WilsonSpatialEstimate.lean) states this estimate as `heat_to_loops`. For the fixed model and rectangle list the choice of $C$ precedes both levels, both fields and the common bound $D$. The smallness test is $\delta K^{12001}\le1$. The theorem `spatial_estimate` applies this result with constants $C^{1000000}$ and $C^{-12001}$ in the comparison used by the probability estimates. That formulation allows the addition of three nonnegative error terms.

[PhysicalSpatialRefinement](../KSRefinement/PhysicalSpatialRefinement.lean) applies the proved comparison to the constructed Wilson stencil. The theorem `KS.PhysicalParameters.spatial_refinement` takes the physical parameters, rectangle list and arbitrary countable physical Hilbert bases. It proves the two rates and absolute summability in `RefinementBound` with no estimate hypotheses.
