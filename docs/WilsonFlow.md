# Lattice Wilson flow

The remaining [deterministic comparison](Slice.md#reduction-to-the-deterministic-wilson-comparison) concerns the solution of the lattice equation at fixed positive times. This guide records the direct lattice estimates. They apply to the choice of positive heat speed in [Energy](../KSRefinement/Energy.lean). Write $a$ for the physical spacing. Measuring lengths in units of $L$ replaces $a$ by $1/N$ for a grid with $N$ sites per side and replaces physical time by time divided by $L^2$.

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

These results control curvature itself. The estimates on its spatial differences, the short-time comparison of the gauge-fixed trajectories and the uniform long-time comparison across grids are separate steps.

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
These are exact identities at finite spacing. A uniform bound on the differentiated solutions still needs estimates on the right sides and a parabolic argument.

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
