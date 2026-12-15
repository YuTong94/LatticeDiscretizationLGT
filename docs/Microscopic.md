# The microscopic law

[Path.initial_orbit](../KSRefinement/TrackQuadratic.lean) proves [`KS.Microscopic.Start`](../KSRefinement/OrbitStart.lean) for a compatible fixed coefficient array, on every sufficiently fine spacetime lattice. The comparison is multiplicative and may discard a constant independent of the field.

## Exchanging one link with a free copy

Write $K_t$ for the exact interacting kernel at physical time $t$ and $P_t$ for the kernel with the magnetic multiplier turned off. Fix a spatial link $e$. Primes indicate exchange of the $e$ coordinates of $U,W$ and of $V,X$ respectively. Lean proves

$$
K_t(U,V)P_t(W,X) \le
\exp\left(\frac{16t}{Ga^2}\right) K_t(U',V')P_t(W',X').
$$

The proof applies at every positive time and every positive spatial period. [BondExchange](../KSRefinement/BondExchange.lean) shows the potential cost using the two possible bases of a changed square and proves preservation of product Haar under the simultaneous exchange. [BondTransfer](../KSRefinement/BondTransfer.lean) integrates the inequality through kernel composition. [HeatExchange](../KSRefinement/HeatExchange.lean) uses the exact free product decomposition, the symmetric splitting and its uniform limit. No bound on the speed of convergence of that splitting is needed.

## A cutoff near the boundary of the chart

Let $U$ be the endpoint. Suppose $f,g$ are continuous nonnegative functions and $g(V)\le C f(V^{e\leftarrow W})$ whenever the cost of $U_e^{-1}W_e$ is at most $r$. Here $C\ge0$ and $V^{e\leftarrow W}$ replaces the single link. If $2Gt\le r$, then [`Family.collar`](../KSRefinement/HeatCollar.lean) gives

$$
\int K_t(U,V)g(V)\,dV\le
2C\exp\left(\frac{16t}{Ga^2}\right)\int K_t(U,V)f(V)\,dV .
$$

Use the free copy started at $U$. The function $1-q(U_e^{-1}W_e)/r$ has expectation at least one half by [the free first moment](../KSRefinement/FreeBond.lean). Multiply by it on the left. Wherever it is positive we may exchange the two copies and apply the assumed comparison. The resulting free integral is one. The price for this estimate is independent of the number of links.

This is a route to the logarithmic kernel bound in §2 using the heat semigroup. The estimate is useful when $g$ is supported where a cutoff varies and the cost of replacing a single bond provides an exponentially small $C$. The construction of the approximate density and the identification of its Taylor coefficients are given below.

## Turning the residual into a slab bound

Let $F_s$ be the candidate density started at $V$ and cut off to a local chart. Use physical time $0<s\le t$. [HeatVariation](../KSRefinement/HeatVariation.lean) differentiates $S_{t-s}F_s$ at positive times. Its derivative is the same semigroup applied to $(\partial_s+H)F_s$. [HeatInitial](../KSRefinement/HeatInitial.lean) derives the initial limit from concentration against uniformly convergent tests. [HeatRatio](../KSRefinement/HeatRatio.lean) sandwiches the terminal value between exponential multiples of the true kernel at $(U,V)$ by monotonicity. This works without dividing by the evolving density.

[HeatResidual](../KSRefinement/HeatResidual.lean) uses a bound by $M L F_s$ plus one cutoff error per link, where $M=2N^2$. If each such error has replacement constant $C_s$ as above, the log comparison costs at most
$$
Mt\sup_{0<s<t}\left(L+2e^{16(t-s)/(Ga^2)} C_s\right).
$$

[HeatProfile](../KSRefinement/HeatProfile.lean) takes $L=C G(Gt)^4$ and $C_s=A e^{-2\delta/(Gs)}$. When $16(t/a)^2\le\delta$, $Gt\le1$ and $2Gt\le r$, the result is at most
$$
M\left(C+\frac{240A}{G\delta^5}\right)(Gt)^5.
$$

The formal conclusion is the same slab profile used by the microscopic comparison. In that numerical profile the intermediate kernel can be set to the true kernel and both auxiliary losses to zero because the full ratio has already been bounded. This argument does not identify a killed process. The hypothesis `Approximation` still requires the initial limit, a terminal value, and differential and cutoff estimates for a concrete candidate.

## Initial concentration and the periodic law

[SlabCoordinates](../KSRefinement/SlabCoordinates.lean) computes the integral in the product exponential chart based at the initial configuration. It uses normalized Haar measure and the same half-angle coordinates as the Hamiltonian. [SlabConcentration](../KSRefinement/SlabConcentration.lean) rescales a product normal of variance $Gs$ to variance one, using the adapted [density identity](../KSRefinement/YMStein.lean). Dominated convergence then gives [`starts_of_chart`](../KSRefinement/SlabDelta.lean). The amplitude multiplying the normal density must be continuous and equal to the inverse Haar Jacobian at $(0,0)$. No volume-independent bound is required for that limit.

[AnalyticStart](../KSRefinement/AnalyticStart.lean) proves the implication from a one-slab test to the restricted physical law. The identity for the temporal plaquette cost holds also at the periodic seam. Kernel uniqueness and symmetry put the terminal test in the correct orientation. A single small-mesh threshold suffices for each cutoff width. The terminal candidate may use any field-independent normalization. Its logarithm, after summation over the time circle, must agree with the chosen trial action up to a constant and the indicated error.

## Computing the residual

For a real logarithm $L_s$ and a nonnegative spatial cutoff $\chi$, set $F_s=\chi\exp L_s$. [SlabCalculus](../KSRefinement/SlabCalculus.lean) takes its first and second derivatives along the Hamiltonian's half-angle circles. [SlabOperator](../KSRefinement/SlabOperator.lean) proves membership in the Hamiltonian graph and gives the residual inside the chart,
$$
\partial_s L_s + V - \frac G2\left(\Delta L_s + \sum_{e,j}(D_{ej}L_s)^2\right).
$$
The remaining terms are indexed by links. The contribution of $e$ is
$$
-\frac G2 e^{L_s}\sum_j\left(D_{ej}^2\chi+2 D_{ej}\chi D_{ej} L_s\right).
$$

[UniformTime](../KSRefinement/UniformTime.lean) promotes the pointwise time derivative to the continuous-function norm using joint continuity and compactness. [SlabCutError](../KSRefinement/SlabCutError.lean) combines these facts. Its theorem `LogTime.build` reduces `Approximation` to the initial limit, the cutoff values, the interior bound where $\chi\ne0$ and a one-link estimate on each displayed cutoff term. There is no division by $\chi$.

## A concrete product cutoff

[CollarBump](../KSRefinement/CollarBump.lean) uses a smooth transition of $2-q/b$ on a single link and bounds both derivatives on the compact group. [CollarProduct](../KSRefinement/CollarProduct.lean) differentiates the product. All unaffected factors are exactly the same after replacement, including in the case that a factor vanishes.

Given the chart radius, [CollarWidth](../KSRefinement/CollarWidth.lean) chooses positive $b,r,\delta$ independent of the period. When the cutoff derivative at link $e$ contributes, the relative cost there lies in $[b,2b]$. If the terminal endpoint has relative cost at most $r$ and the replacement has cost at most $r$ from that endpoint, its relative cost is at most $4r$. The loss of free action $\sigma=\sum_e |X_e|^2/2$ is at least $4\delta$.

[CollarDensity](../KSRefinement/CollarDensity.lean) writes the logarithm as the Gaussian normalization including the Haar constant, minus $\sigma/(Gs)$, plus a correction $B$. It proves the initial limit when $B$ is continuous with $B(0,0)=0$. A change of $B$ of at most $\delta/(Gs)$ leaves a gain of $3\delta/(Gs)$. [CollarError](../KSRefinement/CollarError.lean) spends one third of this gain on the gradient prefactor. [CollarTest](../KSRefinement/CollarTest.lean) proves the single-slab test from these estimates. The remaining hypotheses in `Collar.Correction` concern regularity, the interior differential residual, the first derivatives of the logarithm and the change of $B$ under one replacement. The cutoff and the initial point mass now follow from explicit formulas.

## Interior estimate from the transport equations

[SlabLinear](../KSRefinement/SlabLinear.lean) and [SlabQuadratic](../KSRefinement/SlabQuadratic.lean) compute the link derivatives of the finite series in §2 at arbitrary order $J$. Write $s$ for physical time here, $\tau=s/a$ and $h=Ga$. [SlabExpansion](../KSRefinement/SlabExpansion.lean) proves the identity
$$
\partial_s L_s + V_{\rm phys} - \frac G2(\Delta L_s+|\nabla L_s|^2)
= a^{-1}\operatorname{residual}(\text{jet},J,M,h,\tau)
$$
using the data of the actual gradients, Laplacians and time derivatives. The [transport calculation](../KSRefinement/Slab.lean) therefore gives the interior estimate. [SlabPointwise](../KSRefinement/SlabPointwise.lean) derives all the extensive bounds from a constant $D$ for the individual derivatives, including $D/\tau$ for the phase and $D\tau^j$ for the amplitudes.

[SlabFields](../KSRefinement/SlabFields.lean) gives the candidate with $E=\sigma/\tau+\tau p$. [SlabClock](../KSRefinement/SlabClock.lean) differentiates it at physical time. [SlabOscillation](../KSRefinement/SlabOscillation.lean) bounds the change of $B$ times $Gs$ by
$$
D\tau^2+(J+1)DGs
$$
when the one-link oscillations of $p$ and $u_j$ are bounded by $D$ and $D\tau^j$ respectively.

[Fields.test](../KSRefinement/SlabTestSeries.lean) combines the results at $J=4$. It assumes `Fields.Bounds`, which includes regularity and initial values, the phase and transport equations on the chart, the derivative bounds and the one-link oscillations. It gives `SlabTest` with a specific positive candidate. The equations for the actual short paths are proved below. The extension to full fields is also verified below. The uniform bounds for the physical link sums are a separate requirement.

## Periodic action and choice of aspect

[SlabSeed](../KSRefinement/SlabSeed.lean) identifies the six signed energies $E,-u_0,\ldots,-u_4$ in the existing rooted action. For the periodic configuration $U$, the log of the candidate product equals the time count times the log normalization minus the corresponding energy series, including at the seam. The normalization cancels from the comparison. Its exact numeric value is unnecessary.

[WKB.start](../KSRefinement/SlabStart.lean) gives a positive aspect threshold depending only on the chart and derivative bound. Below this threshold, two hypotheses imply `Microscopic.Start` for the true law.

* `Uniform` asks for the real transport hierarchy and estimates of `Fields.Bounds` for every initial configuration on sufficiently fine grids.
* `Identified` asks for rooted Taylor segments of the six total energies with a single array of jets. This is where spatial locality and identification of the leading quadratic form enter the argument.

The theorem does not require an estimate on the error in a derivative of the exact heat kernel. The construction below discharges `Uniform` and `Identified` for the explicit mesh and gives compatible tensors for the trajectory.

## Short paths in ambient quaternions

Use the unit interval for the path parameter $v$ and write $s$ for dimensionless time. Let $q$ be the quaternion position, $w$ the velocity and $Z(q)$ the sum of the two complementary three-link products for each link. The equation formalized in [TrackForce](../KSRefinement/TrackForce.lean) is
$$
q''=-|w|^2q-s^2\big(|q|^2 Z(q)-\langle Z(q),q\rangle q\big).
$$
The speed square and the inner product here are taken separately on each link. The formula is polynomial, including off the group.

[TrackIntegral](../KSRefinement/TrackIntegral.lean) and [TrackMotion](../KSRefinement/TrackMotion.lean) integrate the acceleration and subtract the mean of its primitive. Adding this result to the endpoint chord gives the next velocity. [TrackPair](../KSRefinement/TrackPair.lean) bounds the products and their differences in the supremum norm. [TrackSolve](../KSRefinement/TrackSolve.lean) proves that the map preserves the closed velocity ball of radius $1/32$ and contracts by $1/2$ for $|s|<1/128$, endpoint chord less than $1/128$, and initial norm less than $3/2$. This includes all spatial periods and physical endpoints with relative angular sup norm less than $1/384$. The solution is unique in this ball, with a geometric iteration error.

[TrackRadial](../KSRefinement/TrackRadial.lean) proves the equation for the scalar defect $f=|q|^2-1$ on each link, namely $f''=-2|w|^2 f$. For unit endpoints it has zero boundary values. [TrackUnit](../KSRefinement/TrackUnit.lean) bounds $\|f\|_\infty$ by $4\|w\|_\infty^2\|f\|_\infty$, so the entire curve lies on SU(2). The variational and transport identities below use this solution.

[TrackFree](../KSRefinement/TrackFree.lean) and [TrackReference](../KSRefinement/TrackReference.lean) identify the solution at zero magnetic coupling with the exact group exponential. [TrackShort](../KSRefinement/TrackShort.lean) bounds the velocity change by $256s^2$ and hence the position change at fraction $v$ of the path by $256s^2v$. The bounds hold on the same interval of times and angular inputs as the contraction theorem. [TrackRestrict](../KSRefinement/TrackRestrict.lean) verifies the change of velocity and of the position integral under restriction to $[0,u]$ and rescaling to $[0,1]$.

## Restrictions and parameter derivatives

[TrackSegment](../KSRefinement/TrackSegment.lean) and [TrackFlow](../KSRefinement/TrackFlow.lean) show that an initial segment is the solution of the shorter boundary problem whenever the smaller endpoints lie in the uniqueness region. In particular if the original velocity norm is less than $1/128$, this holds for every $u\in[0,1]$. The new terminal velocity is $u$ times the original velocity at $u$.

[HalfInverse](../KSRefinement/HalfInverse.lean) proves a general quantitative implicit theorem for these fixed points. The inverse of the linearized equation has norm at most two. [TrackPolynomial](../KSRefinement/TrackPolynomial.lean) bounds the polynomial update in the Banach space of continuous paths. [TrackSmooth](../KSRefinement/TrackSmooth.lean) gives joint derivative bounds of each finite order for position and velocity, with respect to both ambient endpoints and time. The constants depend only on the order. These estimates are in the maximum norm and do not by themselves imply the spatial decay of all coefficient tensors.

[TrackMagnetic](../KSRefinement/TrackMagnetic.lean) identifies the magnetic polynomial with the physical Wilson energy and proves its derivative is minus the sum of the inner products of the staples with the link variations. Four differentiated entries per square contribute after changing the base vertex in two of the sums.

## Physical Hamilton–Jacobi identity

Let $S$ denote the scaled action of the solution,
$$
S=2\int_0^1\sum_e |w_e(v)|^2\,dv+4s^2\int_0^1\operatorname{energy}(q(v))\,dv,
\qquad E_s=S/s.
$$
[TrackEnergy](../KSRefinement/TrackEnergy.lean) uses continuous scalar paths for both terms. [TrackTangent](../KSRefinement/TrackTangent.lean) identifies tangent variations up to both endpoints. [TrackStationary](../KSRefinement/TrackStationary.lean) proves conservation of the difference of the two integrands and integrates the first variation by parts.

[TrackDifferentiate](../KSRefinement/TrackDifferentiate.lean) differentiates the action in a family of paths. [TrackBoundary](../KSRefinement/TrackBoundary.lean) specializes this to a fixed initial endpoint and variable duration and terminal endpoint. At fixed duration the derivative of $S$ is four times the inner product of terminal quaternion velocity with the endpoint variation. At fixed endpoints the derivative of $E_s$ is $4\operatorname{energy}(W)-2\sum_e|w_e(1)|^2/s^2$.

[Within.hamilton](../KSRefinement/TrackHamilton.lean) converts these formulas to the physical left generators. On the short endpoint window and for positive duration it proves
$$
\partial_s E_s + \frac12\sum_{e,j}(D_{ej}E_s)^2=4\operatorname{energy}(W).
$$
Each component $sD_{ej}E_s$ has absolute value at most one. The action is evaluated on the unique small solution of the verified boundary problem. The identity does not use global minimality or a heat-kernel asymptotic assumption. The next two sections construct the higher transport coefficients.

## Why the phase is a minimum

The Hamilton–Jacobi identity above uses stationarity of the small solution. A separate comparison establishes global minimality. [PaperAction](../KSRefinement/PaperAction.lean) first treats continuously differentiable group-valued paths. The competitor needs no chart or velocity bound.

Write $Q$ for the solution, $P$ for its quaternion velocity, $H$ for a competitor with velocity $R$, and $D=H-Q$. Write $S$ for the dimensionless action multiplied by the duration $s$.

* [TrackFaceRemainder](../KSRefinement/TrackFaceRemainder.lean) estimates the change in the magnetic energy after subtracting the linear term. Each plaquette contributes at most $3/2$ times the sum of the four squared chords. Each link occurs twice, giving the constant three.
* [TrackChord](../KSRefinement/TrackChord.lean) uses $\langle Q_e,D_e\rangle=-|D_e|^2/2$ for the normal part of the chord. This controls the error in using a difference of group-valued paths in the first variation.
* [TrackKineticGap](../KSRefinement/TrackKineticGap.lean) bounds $\sum_e |D_e(t)|^2$ by $\int_0^1\sum_e|R_e-P_e|^2$. Combining this with the previous two estimates, [TrackMinimum](../KSRefinement/TrackMinimum.lean) proves
  $$
  S(H,R)\ge S(Q,P)+\frac32\int_0^1\sum_e |R_e-P_e|^2.
  $$
  The same constants work on every spatial period, including one. This also proves uniqueness.

### Finite-energy paths

[PaperMinimum](../KSRefinement/PaperMinimum.lean) extends this quantifier to every finite-energy path. The definition uses a continuous position $H$, an integrable velocity $v$ with integrable squared norm, and the identity
$$
  H_e(t)-H_e(0)=\int_0^t v_e(u)\,du
$$
for every link and time. This is the integral representation of an absolutely continuous path. There is no continuity or size restriction on $v$. Its values on null sets are immaterial.

[TrackWeakParts](../KSRefinement/TrackWeakParts.lean) proves integration by parts by changing the order of the two integrals in the time triangle. [TrackWeakSpeed](../KSRefinement/TrackWeakSpeed.lean) obtains the displacement bound from the primitive and integrability. [TrackWeakExpansion](../KSRefinement/TrackWeakExpansion.lean) expands the kinetic term with the true coefficient two. [TrackWeakMinimum](../KSRefinement/TrackWeakMinimum.lean) proves the same quantitative gap, with equality forcing pointwise equality of positions and almost-everywhere equality of velocities. [Paper.K1_global](../KSRefinement/PaperMinimum.lean) combines the least-action assertion and the full kernel comparison on the same closed endpoint box.

## Transport integrals

Write $p=(X,Y,s)$ and $p_t=(X,q(t),ts)$. [TrackPull](../KSRefinement/TrackPull.lean) proves that the set of short solutions with $\|w\|_\infty<1/128$ is open and closed under restriction, and $(p_u)_t=p_{ut}$. The derivative along $p_t$ at $t=1$ is denoted by $\mathcal R$.

[TrackSuperposition](../KSRefinement/TrackSuperposition.lean) proves smooth dependence of $H(p_t)$ as a continuous function of $t$, with bounds in every finite order from the corresponding bounds for $H$ and $p_t$. Smoothness near the range of the path suffices. [TrackAverage](../KSRefinement/TrackAverage.lean) proves that $I f(t)=\int_0^1 f(tz)\,dz$ is a linear contraction with $t I f(t)=\int_0^t f(z)\,dz$.

For a smooth source $H$, set $h(t)=H(p_t)$. [TrackSources](../KSRefinement/TrackSources.lean) gives derivative estimates for the following two functions of $p$. [TrackTransport](../KSRefinement/TrackTransport.lean) proves their equations,
$$
B_0 H=\int_0^1 I h'(t)\,dt,\qquad
\mathcal R B_0 H=H(p)-H(X,X,0),
$$
$$
B_{j+1}H=\int_0^1 t^j h(t)\,dt,\qquad
(\mathcal R+j+1)B_{j+1}H=H(p).
$$
The first integral vanishes on the diagonal. It needs one extra derivative of the source and has no division by zero. These are general transport identities. Applying them to the physical sources also requires identifying the spatial generator and controlling the sums over links.

## Physical transport hierarchy

[TrackGenerators](../KSRefinement/TrackGenerators.lean) differentiates ambient functions along the physical left rotations, including repeated derivatives. [TrackDirection](../KSRefinement/TrackDirection.lean) expands the terminal velocity in those directions. On unit endpoints this gives
$$
\mathcal R H=s\left(\partial_s H+
\sum_{e,j} D_{ej}E_s\,D_{ej}H\right).
$$

[TrackDiagonal](../KSRefinement/TrackDiagonal.lean) proves that at zero duration the scaled momentum in left coordinates is precisely the angular coordinate of the endpoint. Its divergence on the diagonal equals three for each link. The source of the first coefficient at each link is minus half the divergence of that link's scaled momentum. Subtracting its diagonal value in the equation for $B_0$ gives the required dimension term.

[TrackHierarchy](../KSRefinement/TrackHierarchy.lean) recursively constructs smooth link contributions. Let $w_j$ be their sum. For $w_{j+1}$ the source at link $e$ is
$$
\frac12\sum_a\left(D_{ea}^2 w_j+\sum_{k=0}^j D_{ea}w_k\,D_{ea}w_{j-k}\right).
$$
[TrackAmplitude](../KSRefinement/TrackAmplitude.lean) restores $u_j=s^jw_j$ and computes the time derivatives, spatial derivatives and pairings. The initial values $u_j(U,U,0)$ are zero. [Safe.transport](../KSRefinement/TrackPhysical.lean) proves the complete predicate `Slab.Transport` with the physical action and these coefficients at every finite order and every positive duration in the short domain.

This result concerns derivatives inside the chart. The cutoff test also needs a global regular extension and bounds uniform in the period for the differentiated link sums.

## Extending the solution for the cutoff test

[TrackFreeAction](../KSRefinement/TrackFreeAction.lean) identifies $S(0)$ with half the sum of squares of the angular variables $x$. [TrackCorrection](../KSRefinement/TrackCorrection.lean) integrates the first variation in duration at fixed endpoints. With $q_s$ the path of duration $s$, the result is
$$
S(s)-S(0)=s^2 p(s,x),\qquad
p(s,x)=8\int_0^1 u\int_0^1\operatorname{energy}(q_{us}(t))\,dt\,du.
$$
The correction is smooth through zero and splits as a sum of single-plaquette contributions. Each contribution has derivative bounds of every finite order independent of the period.

[TrackClip](../KSRefinement/TrackClip.lean) uses a smooth scalar cutoff on the duration and each angular coordinate before solving the boundary problem. The arguments stay in the short domain. When the absolute values are below $1/16384$ the arguments are unchanged. [TrackGlobal](../KSRefinement/TrackGlobal.lean) and [TrackFields](../KSRefinement/TrackFields.lean) prove all the requirements of `Fields.Admissible` for this extension, at every finite order.

[TrackInterior](../KSRefinement/TrackInterior.lean) and [TrackCutTransport](../KSRefinement/TrackCutTransport.lean) prove agreement of the physical jet with the extended jet in the smaller chart. This gives the transport equations and the bound $|D_{ej}E_s|\le 1/s$ there. The next sections establish the one-link oscillations and derivatives of the summed normalized coefficients.

## Uniform derivative criterion

For each of $p,w_0,\ldots,w_4$ considered as a function of both endpoints and duration, take the partial derivative in the terminal quaternion at one specified link. The [column estimate](../KSRefinement/TrackColumn.lean) asks for a uniform bound on this linear functional and its first derivative in the ambient product norm. The domain has initial norm at most one, chord norm less than $1/4096$, and absolute duration less than $1/4096$.

[TrackOscillation](../KSRefinement/TrackOscillation.lean) varies a single terminal link along an ambient straight segment. The whole segment stays in this domain. The mean value inequality gives the required oscillation, including when the two physical endpoints differ by a large fraction of the chart width. The first variation of the same column controls the iterated left derivative, including the variation of the left generator.

[Estimates.test](../KSRefinement/TrackBounds.lean) proves the complete test for the explicit fields with constant $8C$ from column bounds with $C\ge 1$. The theorem `AllPeriods.start` reduces the microscopic comparison, for sufficiently short aspect, to the period-independent column bounds and identification of the six rooted arrays. No unspecified family of transport solutions remains in that statement.

## Locality of the characteristic

[TrackPlane](../KSRefinement/TrackPlane.lean) compares spatial neighborhoods by lifting integer offsets from a marked vertex in each period. Suppose the initial and terminal quaternion data match at all offsets of maximum norm at most $R$, and durations coincide. [TrackNeighborhood](../KSRefinement/TrackNeighborhood.lean) proves equality of the velocity approximations after $n$ iterations on the smaller neighborhood of radius $R-2n$. This part permits arbitrary positive periods, including wraparound.

[TrackPropagation](../KSRefinement/TrackPropagation.lean) takes $n=\lfloor R/4\rfloor$. By the contraction estimate the exact velocities differ by at most $\exp(-(\log 2)R/4)$ on the neighborhood of radius $R/2$. The same bound holds for positions, shortened data and the directions used in the transport integrals.

[TrackZone](../KSRefinement/TrackZone.lean) defines nested regions by a bound on velocity. They are preserved by restriction. Between two strictly nested regions there is a positive radius for ambient variations independent of the period. This gives room for subsequent derivative estimates.

## Differentiating the spatial comparison

[TrackAlign](../KSRefinement/TrackAlign.lean) aligns neighborhoods on different tori by shortest integer representatives. The same-period case includes arbitrarily large neighborhoods. For distinct periods the comparison radius must be less than half of each period. [TrackLocal](../KSRefinement/TrackLocal.lean) shows that uniform bounds on derivatives and exponential decay for exactly matching data imply a comparison for approximately matching data.

[TrackPerturb](../KSRefinement/TrackPerturb.lean) and [TrackDirectionDecay](../KSRefinement/TrackDirectionDecay.lean) apply scalar interpolation to pairs of affine variations in two possibly different dimensions. Both base data and directions can have small errors. [TrackLocalLeft](../KSRefinement/TrackLocalLeft.lean) specializes this to the left derivative at the marked site and to the divergence source.

[TrackLocalIntegral](../KSRefinement/TrackLocalIntegral.lean) proves that both transport integrals preserve exponential locality, possibly at a smaller positive rate. In particular the contribution at each link to $w_0$ now has uniform bounds in every fixed derivative order and an exponential comparison across spatial periods. Controlling the derivatives of the summed coefficients also needs estimates for the responses to distant links.

## Summing the normalized coefficients

[TrackDistant](../KSRefinement/TrackDistant.lean) compares varying a distant link with keeping it fixed. Interpolation gives an exponentially decaying bound for the response, including every fixed number of further derivatives. [TrackSum](../KSRefinement/TrackSum.lean) sums the resulting majorant with the uniform torus estimate. This proves a uniform bound for a derivative at one marked link of an extensive sum.

[TrackCompareSum](../KSRefinement/TrackCompareSum.lean) pairs nearby sites using the aligned balls and treats each outer sum separately. [TrackLocalSum](../KSRefinement/TrackLocalSum.lean) proves that the derivative of the sum is again local at its marked link. Applying this once to the gradient and a second time at the same link to the Laplacian closes the recurrence.

[TrackLayerLocal](../KSRefinement/TrackLayerLocal.lean) proves exponential locality of the contributions to $w_j$ at every fixed order $j$. The normalized coefficients have uniform column bounds up to any prescribed finite order. These constants can depend on the order.

## Uniform physical heat-kernel comparison

[TrackFaceDecay](../KSRefinement/TrackFaceDecay.lean) establishes locality for the integrated phase correction. [TrackUniform](../KSRefinement/TrackUniform.lean) combines its column estimates with those of the normalized amplitudes. The explicit fields satisfy the complete uniform test at order four. All periods use a common chart width and bound.

[TrackKernel](../KSRefinement/TrackKernel.lean) gives a pointwise consequence independent of the Taylor identification. For every $G>0$ there are a link chart $d$, positive $c,r,\epsilon$ and finite $C\ge0$ such that, for every positive spatial period $N$, $a>0$, $0<u\le c$ and $Gau\le\epsilon$,
$$
\big|\log K_{au}(U,V)-\log P_{d,G,a,u}(U,V)\big|
\le C\,(2N^2)\,(Gau)^5
$$
whenever all the one-link costs are less than $r$. Here $K$ is the physical heat kernel and $P$ is the explicit fourth-order kernel of [SlabTestSeries](../KSRefinement/SlabTestSeries.lean) with the [solved fields](../KSRefinement/TrackFields.lean). This estimate uses the physical generator, the initial normalization and the one-link exchange estimate. It requires no model of killed diffusion.

[TrackTrace](../KSRefinement/TrackTrace.lean) chooses a sufficiently short aspect and supplies the microscopic law comparison from identification of these energies with the rooted array. The following arguments verify that identification and the required compatibility. The successful-history estimate is a separate problem.

## Every finite transport order

[TrackKernelOrder](../KSRefinement/TrackKernelOrder.lean) proves `KS.Microscopic.Path.short_kernel_all_orders`. This is the uniform error estimate (K1) for the explicit short-time fields. Let $u$ be the aspect, $G>0$ the physical coupling, $a>0$ the spacing, $z=Gau$ and $M=2N^2$ the spatial link count. Fix the local chart. For every natural number $J$, including zero, there exist $c,r,\epsilon,C,\gamma>0$ such that
$$
 P^{[J]}>0,\qquad
 \left|\log\frac{K_{au}(U,V)}{P^{[J]}(U,V)}\right|
 \le C M\left(z^{J+1}+\exp(-\gamma/z)\right)
$$
for all periods, couplings and spacings when $0<u\le c$, $z\le\epsilon$ and the relative cost of every link is less than $r$. Since $q=1-\cos(d/2)$ on the injectivity region, shrinking a closed distance threshold puts every pair strictly inside the chart. Taking $c\le1$ makes the separate bound $Ga\le\epsilon$ in §2 sufficient as well.

* [TrackAllOrders](../KSRefinement/TrackAllOrders.lean) combines the first and second derivatives, the equations and the oscillation estimates at every finite truncation. The derivative bound depends on $J$. The width precedes the choice of $J$.
* [SlabAllOrders](../KSRefinement/SlabAllOrders.lean) gives the actual positive exponential and proves its logarithm formula. The original differential test measures interior error in units of $Gz^4$. The new lemma `scaledError_rate` proves the exact change of units giving $C_J G z^J$ at positive time.
* [HeatAllOrders](../KSRefinement/HeatAllOrders.lean) bounds the convolution of the residual directly, retaining the exponential. The explicit repair price is proportional to $G$. Integrating it over the physical time $au$ gives an extra factor $z\le1$ and leaves a constant independent of $G$.
* The identity `parametrix_four` recovers the same fourth-order kernel used in the proof of (P). This result addresses the logarithmic error itself. The [minimum](#why-the-phase-is-a-minimum) has a separate proof. The Van Vleck formula and the analytic connected-support representation in (K2) are mathematical arguments in the paper. The checked localization uses real derivatives through any given finite order.

## Local spacetime densities

[TrackRotate](../KSRefinement/TrackRotate.lean) and [TrackEquivariance](../KSRefinement/TrackEquivariance.lean) show that endpoint frame rotations commute with the polynomial boundary problem, including at nearby nonunit endpoints. This permits differentiation of the identities. [TrackColor](../KSRefinement/TrackColor.lean) and [TrackInvariant](../KSRefinement/TrackInvariant.lean) prove the rotation law for the left derivatives and momentum. The two color matrices cancel in each contracted term, giving gauge invariance at every order of the transport recurrence.

[TrackSiteAction](../KSRefinement/TrackSiteAction.lean) assigns each spatial vertex its two outgoing kinetic terms and its positive plaquette. It also assigns the signed amplitudes $-c^j w_j$ by their outgoing links. [TrackSlab](../KSRefinement/TrackSlab.lean) proves exact summation on periodic spacetime grids and invariance under periodic changes of frame for $0<c<\mathrm{radius}$ and sufficiently small plaquettes. [TrackSlabBox](../KSRefinement/TrackSlabBox.lean) supplies a common exponential comparison for these six densities between two tori with matching boxes. Only one layer of the box is lost in forming the gauged next endpoint. This proves the finite-volume locality and balance inputs to Taylor extraction.

## Identifying the initial tensors

[TrackSlabJets](../KSRefinement/TrackSlabJets.lean) bounds every fixed order of the derivatives of the rooted densities on a common ball of bounded logarithmic fields. Evaluation at any lifted edge is a bounded linear map of norm at most one. The terminal endpoint uses a product of three links. Both estimates are independent of the period.

[CoverCoefficient](../KSRefinement/CoverCoefficient.lean) now lets a family of site assignments specify the hypothesis for its gauge identity. The physical slab needs no extra hypothesis. Shell matching still requires an explicit `Balance` proof that the sum is exact on a common neighborhood and that color invariance suffices. The direct and stationary choices supply their respective proofs. This allows [TrackAssignment](../KSRefinement/TrackAssignment.lean) to use the same infinite-volume construction and Taylor remainder estimate for the microscopic densities. [TrackInitial](../KSRefinement/TrackInitial.lean) selects a positive exponential weight below the decay rate. Decreasing that weight leaves the finite-volume functions unchanged.

The principal quadratic coefficient requires a separate calculation. [TrackLinear](../KSRefinement/TrackLinear.lean) and [TrackFirstOrder](../KSRefinement/TrackFirstOrder.lean) identify the linearized fixed point by uniqueness. [TrackMaxwell](../KSRefinement/TrackMaxwell.lean) computes the derivative of the projected magnetic force on imaginary quaternions. [TrackPack](../KSRefinement/TrackPack.lean), [TrackSignals](../KSRefinement/TrackSignals.lean) and [TrackPulse](../KSRefinement/TrackPulse.lean) combine the three real periodic Maxwell solutions, including the temporal links in the terminal condition.

[TrackSquareLimit](../KSRefinement/TrackSquareLimit.lean), [TrackEndpoints](../KSRefinement/TrackEndpoints.lean) and [TrackLinearPower](../KSRefinement/TrackLinearPower.lean) give the quadratic limit along each probe. The identity for unit quaternions expresses the plaquette cost as half the squared chord, so only first variations enter this limit. [TrackQuadratic](../KSRefinement/TrackQuadratic.lean) equates it with half the second derivative on every periodic probe. Taking the common limit and using uniqueness of the canonical tensors proves the prescribed quadratic coefficient exactly.

[PhysicalTrajectory](../KSRefinement/PhysicalTrajectory.lean) constructs the regular trajectory from these tensors for every sufficiently large initial time count and arbitrarily large minimum group size. Its `blocked_power` theorem compares the two blocked physical laws in total variation at a common scale. The estimate for flowed loops in `Trajectory.refinement` takes `Trajectory.Histories` as an argument. The [reconstruction estimates](Slice.md) and [Wilson comparison](WilsonFlow.md) supply the required control in the physical proof.
