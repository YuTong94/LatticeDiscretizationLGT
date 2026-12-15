# Uniform exponential bounds for spatial refinement

**Lean derives uniform exponential inverse bounds in §§4.3–4.7 from explicit estimates on the original matrices and the local interactions.** The proof constructs the minimum and chooses one positive decay exponent before the refinement depth, cutoff and torus dimensions. No estimate for the nonflat inverse at a previous level enters the argument. The remaining model-specific problem is to construct the input data for the interacting Kogut–Susskind block at every regular background.

**The main entry points answer different questions.** All names below are relative to the namespace `KS`. Each file is in the source directory `KSRefinement`.

| Question | Start here |
|---|---|
| How is a level-independent bound obtained for the four matrices? | [`Refinement.lean`](../KSRefinement/Refinement.lean) · `Decay.all_refinements` |
| Where is the critical point constructed, independently of that choice of paths? | [`Phase.lean`](../KSRefinement/Phase.lean) · `Decay.uniform_phase` |
| When do regular dyadic fields satisfy the smallness conditions? | [`RegularPhase.lean`](../KSRefinement/RegularPhase.lean) · `Decay.regular_refinements` |
| Which theorem applies to the actual nonlinear constrained energy? | [`ReferenceGap.lean`](../KSRefinement/ReferenceGap.lean) · `Flat.uniform_classical_minimum` |
| How does one get the change in energy in (8)? | [`Morse.lean`](../KSRefinement/Morse.lean) · `Decay.Phase.Solved.morse` |
| Where do these estimates enter (P)? | [`PhysicalParameters.trajectory_exists`](../KSRefinement/PhysicalTrajectory.lean) constructs the physical trajectory. [`PhysicalParameters.spatial_refinement`](../KSRefinement/PhysicalSpatialRefinement.lean) applies the final deterministic estimate, as explained in the [status guide](Status.md). |

## The uniform estimate

**Distances count cells of the current block lattice.** An index consists of three periodic coordinates of arbitrary positive integer side counts and one of a fixed finite set of internal labels. The distance is the maximum of the three shortest cyclic coordinate distances. Distinct labels in the same cell have distance zero. For a real matrix $K$ on a nonempty index set, the weighted row norm is

$$
\lVert K\rVert_{\eta}
=\max_i\sum_j e^{\eta d(i,j)}\lvert K_{ij}\rvert .
$$

**The flat comparison fixes a positive gap independently of the volume.** Write $\gamma>0$ for the coercivity constant of the original quadratic form relative to squared curl. Let $A,B>0$ bound the absolute row and column sums of the plaquette filling matrix in the tree gauge. Define

$$
g_0=\min\{1,\gamma/(AB)\},\qquad g=g_0/4.
$$

**The conclusion holds simultaneously for all nonnegative shifts.** For one choice of $\eta,V,W>0$, each of the four real symmetric matrices below satisfies $K\succeq gI$, $\lVert K\rVert_\eta\le W$, and

$$
\boxed{\displaystyle
\lVert (K+uI)^{-1}\rVert_{\eta}\le \frac{V}{g/2+u}
             =\frac{V}{g_0/8+u}\qquad (u\ge0).}
$$

**The four matrices in the phase theorem come from the same energy.** With $E$ the phase, $m$ its interior minimum on the chart and $v$ a displacement in the uniform ball, they are

$$
 E''(0),\qquad E''(m),\qquad E''(m+v),\qquad
 \overline H(v)=2\int_0^1(1-t)E''(m+tv)\,dt .
$$

**The Lean statement establishes invertibility explicitly.** The predicate `Decay.Controlled` includes both multiplication identities at each shift. The bound implies entrywise exponential decay, and `Controlled.one_add` gives the manuscript's form with numerator $V/\min\{1,g/2\}$ and denominator $1+u$.

**The quantifier order is the uniformity claim.** Fix the grouping ratio, internal labels, geometry constants, forward exponent and polynomial bounds. The theorem `uniform_phase` first chooses a localization radius, curvature tolerance, rate, row constants, chart radius and gradient tolerance. Only then does it quantify over the cutoff family member, arbitrary blocking depth, three side counts and phase. Those choices apply at every admissible level. The theorem `common_rates` combines finitely many kinds of preliminary and grouped steps by taking the minimum rates and gaps and the maximum numerator. Each kind may have infinitely many instances.

**The dyadic specialization makes the smallness threshold precise.** For $h_n=a_0 2^{-n}$, the manuscript uses a regularity exponent $0<e\le 1/100$. Take fixed $G,s>0$ and fixed $K_0,D\ge0$. Under

$$
 0\le\delta\le K_0(Gs h_n)^{1/2-e},
 \qquad \lVert E'(0)\rVert_\infty\le D\delta ,
$$

one $n_0$ suffices for all $n\ge n_0$, even as the number of earlier blocking steps varies independently. This is the conclusion of `regular_refinements`. The theorem does not infer positivity for coarse, irregular backgrounds. Extending a bound through any exceptional initial levels requires corresponding positive gaps there.

## Uniform gaps for the actual periodic flat rule

For $s=2^k$ let $X$ consist of a free fine bond and a color, $Y$ of a coarse bond and a color, and $Z$ of a fine site, an ordered pair of directions and a color. [The three matrices](../KSRefinement/FlatSystem.lean) $L,R,C$ use the [finite section and curl filling](Gaussian.md#a-finite-right-inverse-at-identity). The source values extend by zero on the trees. Here $R$ denotes the explicit local section. The orthogonal projection is computed separately from $L$.

For fixed $k$, there exist $g,D>0$ independent of both periods such that

$$
LR=I,\qquad LL^*\ge g I,\qquad
Lx=0\ \Longrightarrow\ \|x\|_2^2\le D\|Cx\|_2^2.
$$

The proof [splits fine sites into anchors and offsets](../KSRefinement/ResidueEnergy.lean). For each fixed displacement the anchors stay distinct on every torus. This controls [the sum of squared stencil values](../KSRefinement/TorusStencil.lean) even when distinct displacements wrap to the same point. The [covering estimates](../KSRefinement/FlatEnergy.lean) descend to [one channel](../KSRefinement/ScalarConstraint.lean) and then to [all colors](../KSRefinement/ColorMatrix.lean). These bounds apply to all positive coarse periods, including a period of one.

[The logarithmic maps](../KSRefinement/ConstraintMaps.lean) use exactly these source and target indices. [The connector calculation](../KSRefinement/ConnectorRate.lean) identifies each color of the derivative, including the vertex terms for the raw convention. [`Flat.hard_derivative` and `Flat.plaquette_derivative`](../KSRefinement/SmoothConstraint.lean) prove that the Fréchet derivatives at identity are $L$ and $C$ respectively.

[Small curvature excludes zeros of the quaternion denominators](../KSRefinement/RegularWords.lean) by putting each dependency box in its own tree gauge. The actual group map is [smooth there](../KSRefinement/SmoothWords.lean). In particular, [`Flat.smooth_box`](../KSRefinement/ChartSmoothBox.lean) gives one radius for the coarse curvature and the sup norm of the free coordinates on which the hard map is smooth to every finite order. [The higher derivative estimates](#higher-derivatives-of-the-constraint) are uniform on a small-curvature box.

Consequently, if the quadratic form $H$ dominates $\gamma\|Cx\|_2^2$, then `Flat.uniform_hessian` gives gap $\min(1,\gamma/D)$ for the projected form plus the auxiliary Gaussian. For the actual periodic Gaussian assignment this input is now proved. [`Flat.curl_total`](../KSRefinement/TorusPower.lean) sums the extraction inequality over the periodic roots with both orientations of every plaquette. [Polarization](../KSRefinement/PolarMatrix.lean) on pairs of basis vectors identifies the matrix $H$ with $x^THx=2Q(x)$ where $Q$ is the assigned Gaussian energy. [`Flat.gaussian_gap`](../KSRefinement/GaussianMatrix.lean) has a single positive lower bound for all positive input ratios and both periods at fixed grouping and short slab aspect.

### Connection to the classical energy

[The difference estimate](../KSRefinement/AssignedDifference.lean) controls the two arguments of the assigned bilinear form using exponential weights. The [ordered paths](../KSRefinement/LocalGaussianError.lean) have a quadratic coordinate error growing at most quadratically in their distance from the root. [The resulting Gaussian energy error](../KSRefinement/GaussianCubic.lean) is cubic in the supremum norm, with one volume factor.

Let $F_t$ be [the scaled trial polynomial](../KSRefinement/ClassicalTrial.lean) in the free fine coordinates about identity. For positive coupling this is $t$ times the trial action. At zero it is the classical term. For a regular interaction, [`Flat.trial_bound`](../KSRefinement/TrialExpansion.lean) proves

$$
|F_t(x)-Q(x)|\le C V (t+\|x\|_\infty)\|x\|_\infty^2.
$$

Here $V$ is the number of fine sites. The bound holds for $t\ge 0$, $t+12\|x\|_\infty\le 1$ and $\|x\|_\infty$ below a fixed logarithm radius. The constant precedes the periods, grouping and microscopic ratio. [The one-dimensional Taylor limit](../KSRefinement/LineTaylor.lean) and [polarization](../KSRefinement/PolarHessian.lean) identify this quadratic term with half the second Fréchet derivative. [`Flat.classical_hessian`](../KSRefinement/ClassicalHessian.lean) proves that the energy and its first derivative vanish at identity, and its Hessian is the Gaussian matrix. `Flat.derivative_gaps` proves both gaps directly for the derivatives of the hard equation and the classical trial energy. The Gram constant depends on the grouping. The projected Hessian constant also uses the short aspect parameter. Extending the gap to nonflat backgrounds and a full neighborhood of a constrained minimum is a separate estimate.

### The constrained Hessian

[The constrained energy](../KSRefinement/ConstrainedEnergy.lean) on the full space of Gaussian coordinates is
$$
 E(y)=F_B(z(y))+\tfrac12\|P_By\|_2^2 .
$$
Here $F_B$ is the rooted trial polynomial evaluated at the translated free links and $z$ is the actual solution of (5). The [normal energy](../KSRefinement/NormalEnergy.lean) is the one in the coarea theorem. The [second derivative chain rule](../KSRefinement/HessianPullback.lean) gives the matrix of
$$
 D^2 E(y)[u,v]=D^2F_B(z)[Dz\,u,Dz\,v]+DF_B(z)[D^2z[u,v]]
                  +\langle P_Bu,P_Bv\rangle .
$$
This holds everywhere the solution estimate applies and $\|z\|_\infty<1/3$, for $|t|\le1$.

[At $B=I,y=0,t=0$](../KSRefinement/ConstrainedGap.lean), $z=0$, $Dz=K_I$ and $DF_I(0)=0$. Thus the classical energy and its gradient vanish, and its Hessian is exactly $K_I^* H K_I+P_I^*P_I$, where $H$ is the Gaussian matrix. `Flat.constrained_gap` proves the positive lower bound before choosing the two periods and the incoming ratio. The estimates below control the second derivative term involving $DF_B$ throughout a uniform box.

### The local constraint correction

Write $J=I+R_B(C'_B(z)-L_B)$, $D=J^{-1}K_B$, $W=J^{-1}R_B$. [Differentiating the rectification identity twice](../KSRefinement/LevelSecond.lean) gives $D^2z[u,v]=-W D^2 C_B(z)[Du,Dv]$. With $w=W^*\nabla F_B(z)$, [the actual constrained Hessian](../KSRefinement/ConstraintForm.lean) therefore satisfies
$$
 E''(y)=D^*\left(F_B''(z)-\sum_a w_a C_{B,a}''(z)\right)D+P_B.
$$
[The hard-map derivatives](../KSRefinement/HardLipschitz.lean) are uniformly Lipschitz on a common box. [Each contracted second derivative](../KSRefinement/ContractRows.lean) has range at most eight coarse cells. [The correction](../KSRefinement/ConstraintRows.lean) has weighted row norm bounded by $H\|w\|_\infty$. Changing $(z,w)$ to $(z',w')$ changes it by at most $H\|w'-w\|_\infty+L\|z'-z\|_\infty\|w\|_\infty$ in the same norm, uniformly in both periods.

### The uniform energy box

[The product and inverse estimates](../KSRefinement/RowControl.lean) control a matrix and its Lipschitz variation in the same exponentially weighted row norm. Applied to [the two factors $D$ and $W$](../KSRefinement/RectifiedRows.lean) and their transposes, these estimates control [the full expression above](../KSRefinement/PulledRows.lean), including the variation of the multiplier. The [reference Hessian](../KSRefinement/ReferenceCorrection.lean) is
$$
 H_{\rm ref}(B)=K_B^* F_B''(0) K_B+P_B^*P_B .
$$
At zero free coordinates $J=I$. The correction there is of order $\delta$ by the small gradient estimate. Moving to $z(0)$ costs another term of order $\delta$ by the size bound for (5).

For a regular interaction and a fixed grouping depth, [`Flat.uniform_energy_bounds`](../KSRefinement/EnergyBox.lean) chooses the chart, a radius $d>0$, a rate $\theta>0$ and finite constants before either period, the repeating background, the incoming ratio and $|t|\le1$. On $\|y\|_\infty,\|y'\|_\infty,\delta\le d$, with all coarse face gaps at most $\delta$, it gives
$$
\begin{aligned}
 \|E''(y)\|_\theta &\le U, &
 \|E''(y)-E''(y')\|_\theta &\le V\|y-y'\|_\infty,\\
 \|\nabla E(0)\|_\infty &\le M\delta, &
 \|E''(y)-H_{\rm ref}(B)\|_\theta &\le V\|y\|_\infty+D_0\delta.
\end{aligned}
$$
The reference retains the actual background and its holonomy. Its uniform positive lower bound at small curvature requires a further argument.

### A local penalty and the pure-gauge gap

For the classical energy ($t=0$), set $H_B=F_B''(0)$ and $L_B=C_B'(0)$. Instead of localizing the projection, [the comparison uses the free matrix](../KSRefinement/PenalizedGap.lean)
$$
 A_B=H_B+w L_B^*L_B .
$$
The penalty has finite range. Suppose the flat bounds on $H_I$ and $R_I$ are $U$ and $C$ in both row and column norms. Positivity of the unconstrained Gaussian gives $\langle K_Iv,H_I K_Iv\rangle\le 2\langle v,H_Iv\rangle+2U\|P_Iv\|_2^2$. Since $\|P_Iv\|_2\le C\|L_Iv\|_2$, the choice $w=(U+1/2)C^2$ transfers a projected gap $b$ to a gap $b/2$ for $A_I$. Conversely, a gap $e$ for $A_B$ gives a gap $\min(e,1)$ for $H_{\rm ref}(B)$ by restriction to the kernel and the unit normal term. [The penalty and the forward row bounds](../KSRefinement/PenaltyControl.lean) are uniform in both periods and the incoming ratio.

[The finite frame rotations](../KSRefinement/FrameRotation.lean) preserve squared mass. [The linearized constraint](../KSRefinement/SpinVariation.lean) intertwines the two rotations. For [the energy Hessian](../KSRefinement/RotatedTrial.lean), only the quadratic density must be gauge invariant. The higher terms have a cubic error at a pure gauge. [`Flat.pure_reference`](../KSRefinement/PureGaugeGap.lean) proves a uniform projected gap for every periodic gauge transform of the identity. A flat field with nontrivial holonomy may require a nonperiodic frame on the cover.

### Localizing the classical gap

[`Flat.large_penalty`](../KSRefinement/LargePenalty.lean) proves a positive gap for $A_B$ on **all** sufficiently large periods, uniformly in the incoming ratio and the repeating field with sufficiently small plaquettes. It does not impose a condition on holonomy.

1. Choose the tent-window radius $M$ from the pure-gauge gap $e$ and the forward row bound, so the localization error is at most $e/4$.
2. [Continuity of the constraint derivative on the cover](../KSRefinement/SlopeLocality.lean) and [finite range of its Gram term](../KSRefinement/PenaltyLocality.lean) combine with the [free-energy comparison](#local-changes-of-the-free-energy). The growth estimate converts entry errors to [window row errors](../KSRefinement/PatchRows.lean) of at most $e/4$. This determines a larger radius $R$ and a link tolerance $u$.
3. Choose an integer $K>R$. If both side counts exceed $2(K+1)$, the [periodic frame](../KSRefinement/PatchFrame.lean) built from signed displacements agrees with the tree frame at both ends of every edge of the patch. A different frame is allowed at each center. Its pure gauge differs from $B$ by at most $2K\delta$ there. Choose $\delta$ so this is at most $u$.
4. The quadratic partition gives a gap of $e/2$. No comparison of two inverse Gram matrices is required.

### Removing the period threshold

[Repetition](../KSRefinement/RepeatedSum.lean) gives the factor $L^3$ for sums on the torus with periods $(LN,LT)$ of an $(N,T)$-periodic function. [The repetition map](../KSRefinement/RepeatFields.lean) preserves the lifted variation, including its zeros on the cube trees. The hard equation commutes with repetition. [Differentiating these identities](../KSRefinement/RepeatEnergy.lean) gives
$$
 \langle v^{(L)}, A_B^{(L)} v^{(L)}\rangle=L^3\langle v,A_B v\rangle,\qquad
 \|v^{(L)}\|_2^2=L^3\|v\|_2^2.
$$
Choose $L$ large enough and cancel the common factor. [`Flat.classical_reference_gap`](../KSRefinement/ReferenceGap.lean) then restricts to the kernel and proves the projected gap for every pair of positive periods. It assumes a regular interaction and a sufficiently small bound on the coarse plaquettes. It includes flat fields with nontrivial holonomy.

### Minimization on the Gaussian chart

[`Flat.uniform_minimum`](../KSRefinement/UniformMinimum.lean) assumes $H_{\rm ref}(B)\ge bI$ for $b>0$. It chooses the radii, costs and decay rate before the periods, the field, the incoming ratio and $|t|\le1$. [The radius selection](../KSRefinement/MinimumScale.lean) ensures that $V a<b/4$ and $D_0\delta\le b/4$. Thus the gap is at least $b/2$ on the ball of radius $a$ and $b/4$ on the doubled ball. [The choice of exponential rate](../KSRefinement/EnergySpectrum.lean) uses the growth bound for the fine coordinates, with the same rate on every torus.

[The frozen Hessian iteration](../KSRefinement/EnergyMinimum.lean) converges from zero to an interior point $x$ with $P_Bx=0$ and $\|x\|_\infty\le L\delta$. It is the unique critical point on the doubled ball. For every $\|y\|_\infty\le2a$,
$$
 E(x)+\tfrac{b}{8}\|y-x\|_2^2\le E(y).
$$
[The solution at $x$](../KSRefinement/EnergyWell.lean) blocks exactly to $B$ and satisfies $\|z(x)\|_\infty\le 2C(L+\mathrm{originCost}(k))\delta$. This bound depends on the grouping depth. The [comparison with the exact Gaussian minimizer](#linearized-equations-on-a-patch) supplies the sharper plaquette factor.

[The multiplier equation](../KSRefinement/MinimumEquations.lean) holds at this very solution. For the free energy $E$ and the Jacobian $J$ of the hard equation, $\nabla E(z)=J(z)^\top p$ with $\max(\|z\|_\infty,\|p\|_\infty)\le D\delta$. The constant is chosen before the periods, incoming ratio and coarse field. [The proof](../KSRefinement/ChartMultiplier.lean) applies the transpose of the inverse chart derivative to the gradient. Stationarity and the vanishing normal term put the result in the range of the linear constraint transpose. The right inverse then recovers $p$ with a uniform norm bound.

At fixed small curvature this system can be [repeated on larger tori](../KSRefinement/EquilibriumRepeat.lean). To test a first variation in an arbitrary direction, sum its translates by the periods of the smaller torus. [The sum descends](../KSRefinement/PeriodicVariations.lean), and every translate contributes the same value to the first variation. This argument requires no uniqueness of the multiplier. With the additional hypothesis of root color invariance, [a periodic frame change](../KSRefinement/EquilibriumGauge.lean) transports both the stationary solution and its multiplier by the corresponding rotations. The supremum bounds increase by at most a fixed factor of six.

For $\|v\|_\infty\le a$, the average $H(v)=2\int_0^1(1-u)E''(x+uv)\,du$ also has gap $b/4$. [Taking the directional derivative of a whole row](../KSRefinement/RowVelocity.lean) provides the weighted bounds along these segments. `EnergyWell.morse` supplies a positive square root $S$ with weighted bounds on both $S$ and $S^{-1}$, and proves $E(x+v)-E(x)=\|Sv\|_2^2/2$. The spectral logarithm is controlled at the same rate. The [smooth substitution](#the-smooth-morse-substitution) below uses the same minimum and a smaller uniform radius.

For the classical energy ($t=0$), [`Flat.uniform_classical_minimum`](../KSRefinement/ReferenceGap.lean) supplies the reference gap and proves the full `EnergyWell` conclusion on all positive periods. At zero curvature the size estimate gives $x=0$. The regularity of the interaction is still required.

### Differentiation of the infinite density

[`Smooth.density_bound`](../KSRefinement/SmoothDensity.lean) controls a rooted density in any real normed parameter space. If the derivative of each link at order $j\le n$ has operator norm at most $a^j$, a tuple of length $k$ and radius $R$ costs at most a constant times $(6ka(1+R))^j$. The estimate counts repeated traversals of a periodic link. The exponential weight absorbs $(1+R)^n$, so the original coefficient norm controls the differentiated series. The bound is uniform over the root and the two periods.

[The link extension](../KSRefinement/ClippedLinks.lean) agrees with the exact exponential chart for $\|x\|_\infty<1/3$. [The root estimate](../KSRefinement/SmoothPolynomial.lean) holds before summing over sites. [`Flat.local_derivatives`](../KSRefinement/TrialDerivatives.lean) gives $C_n D V$ for the scaled polynomial and all derivatives through order $n$ in that box when $|t|\le 1$ and every coefficient norm is at most $D$. It allows arbitrary reference fields. This is a bound in the operator norm for the supremum norm. For spatially weighted estimates a separate argument removes the volume factor.

### Spatial decay in the free coordinates

[The tail identity](../KSRefinement/DensityReach.lean) splits the polynomial at any real distance $R$. Tuples whose loops may reach distance $R$ form a new coefficient array at exponent $\mu/2$ with norm at most $D\exp(\mu(1-R)/2)$. [Erasing a free coordinate](../KSRefinement/DirectionalReach.lean) outside that distance leaves the rest unchanged. The chain rule for this projection makes the short contribution vanish whenever any slot of a derivative is that coordinate. This works even if several traversals or derivatives use the same link.

[Each root](../KSRefinement/RootDecay.lean) therefore gives exponential decay in the distance from the root to any specified derivative slot. [Summing over roots](../KSRefinement/TrialDecay.lean) uses two slots $i,j$ and the triangle inequality. The resulting bound for the translated free energy is
$$
 |D^n F_B(x)[m_1,\ldots,m_n]|
 \le C_{k,n} e^{-\mu d(i,j)/6}\prod_l\|m_l\|_\infty ,
$$
where two specified slots are coordinate vectors at $i,j$ and may coincide. The distance uses coarse cells. The constants for a regular interaction are uniform in both periods, all incoming ratios, arbitrary backgrounds, $|t|\le 1$ and $\|x\|_\infty<1/3$.

[The higher tensor theorem](../KSRefinement/TrialTensorRows.lean) pins one slot of $D^{n+1}F_B$. It gives a majorant chosen before the evaluation point whose sum over the remaining $n$ slots, weighted by $\exp(\eta\sum_l d(i,j_l))$, is bounded uniformly for $\eta=\mu/(12(n+1))$. [The Hessian and its differences](../KSRefinement/FreeRows.lean) have row bounds at exponent $\mu/12$. The [mean value proof](../KSRefinement/HessianLipschitz.lean) leaves the displacement as an arbitrary direction, giving a bound proportional to its supremum norm. These results concern the free variables before solving the nonlinear equation.

### Local changes of the free energy

[`Flat.free_locality`](../KSRefinement/FreeLocality.lean) gives the following estimate for every finite $n\ge1$ and every $\varepsilon>0$. Fix one direction in the derivative to a coordinate unit vector at $i$. If two backgrounds are sufficiently close on a sufficiently large coarse box about $i$, then
$$
 \big|D^n F_B(0)[v_1,\ldots,v_n]-D^n F_{B'}(0)[v_1,\ldots,v_n]\big|
 \le\varepsilon\prod_j\|v_j\|_\infty .
$$
The box and tolerance are independent of the periods, the ratio, $|t|\le1$ and the chosen directions. The backgrounds can differ arbitrarily outside that box.

For a single root, [interpolation](../KSRefinement/RootInterpolation.lean) uses an extra scalar coordinate to rotate the links by small relative angles. [A derivative of order $n+1$](../KSRefinement/DerivativeSlice.lean) bounds the change of the order $n$ derivative between the two slices. [The exterior comparison](../KSRefinement/RootLocality.lean) uses exact agreement of short words and spends half of the weight on the tail. To sum over all roots, the proof keeps an exponential factor of rate $\mu/4$ in the distance to $i$.

For the Euler equation the error must also vanish with the curvature. Suppose $0<\delta\le1/25$, both coarse curvatures and the common displacement have norm at most $\delta$, and the backgrounds agree within distance $2R$ of $i$. Then [the gradient at the displaced point](../KSRefinement/LocalGradient.lean) satisfies
$$
 |(\nabla F_B(x)-\nabla F_{B'}(x))_i|\le C\delta \exp(-\mu R/4).
$$
[The short part of each rooted energy increment cancels](../KSRefinement/IncrementLocality.lean). The tail costs at most $C\delta^2\exp(-\mu R/2)$, so taking a step $\delta\exp(-\mu R/4)$ gives the stated derivative bound. For the [constraint force](../KSRefinement/LocalMultiplier.lean), sufficiently small displacement and curvature together with local closeness of $B$ to the identity give $|((J_B(x)-L_1)^\top p)_i|\le\varepsilon\|p\|_\infty$. The patch radius and tolerances are independent of the periods.

### Linearized equations on a patch

Let $(x,p)$ be a constrained equilibrium on $B$. Choose a periodic cutoff field $V$ agreeing with $B$ on the patch, and let $d$ bound the two coarse curvatures, the chord of each link of $V$, and both $\|x\|_\infty$ and $\|p\|_\infty$. Define $F$ by the [absolute logarithms](../KSRefinement/AbsoluteField.lean) of the fine field with reference $V$ and displacement $x$, and $a=\log V$. Write $H$ for the Gaussian matrix and $L$ for the hard differential at the identity. For any $\varepsilon>0$, [the two residual estimates](../KSRefinement/PatchEquations.lean) give, at interior coordinates,
$$
 |(LF-a)_j|\le\varepsilon d,\qquad
 |(HF-L^\top p)_i|\le(\varepsilon+C e^{-\mu R/4})d.
$$
The first estimate uses agreement to distance five. The second needs agreement to distance $9+2R$ for $R\ge0$. The uniform upper bound on $d$ may depend on $\varepsilon$. The fixed nine cells account for a column radius of four and an evaluation radius of five. The coefficient $C$ is fixed before $\varepsilon$. The proof combines [quadratic Taylor bounds](../KSRefinement/EulerTaylor.lean) with a [change of coordinates](../KSRefinement/ChartTranslation.lean) whose derivative is block diagonal on links. The [force estimate in absolute coordinates](../KSRefinement/AbsoluteGradient.lean) accounts for that derivative.

[The stability identity](../KSRefinement/EulerInverse.lean) writes $F-Ga$ as a sum of two matrices applied to these residuals. Here $G$ denotes the exact periodic Gaussian minimizer. Both matrices have [uniform exponential rows](../KSRefinement/EulerRows.lean). The [interior estimate](../KSRefinement/EulerStability.lean) now yields the [nonlinear comparison](../KSRefinement/GaussianComparison.lean)
$$
 |(F-Ga)_i|\le C(\varepsilon+\exp(-\eta R))d
$$
when the backgrounds agree to distance $9+3R$ at $i$. Crucially, $C,\eta$ and the nine-cell offset precede $\varepsilon$. The only smallness threshold depending on $\varepsilon$ is the upper bound on $d$.

### Cutoff for the Gaussian input

[In the periodic tree frame](../KSRefinement/TaperPatch.lean) with periods larger than $2(4K+1)$, links within distance $4K$ have chord at most $8K\delta$. [Multiply their angles](../KSRefinement/TaperField.lean) by $\min(1,\max(0,2-r/K))$ at distance $r$ from the chosen cell and exponentiate to obtain $V$. A step changes this factor by at most $1/K$. For $K\ge1$ and $\delta$ sufficiently small at that radius, [the input curl estimate](../KSRefinement/TaperCurl.lean) is
$$
 \|\mathrm{curl}(\log V)\|_\infty \le (1+17\,\mathrm{coordCost})\delta .
$$
This constant is independent of $K$ and the grouping depth. The estimate includes plaquettes that meet the taper. [The four-link remainder](../KSRefinement/AngleFace.lean) controls both the logarithm of a product and the conversion back to chord distance.

### The small gradient

[The root bound](../KSRefinement/RootCurvature.lean) is quadratic in the plaquette bound $\delta$ because each monomial has at least two loop factors. [Changing one coordinate](../KSRefinement/CoordinateCost.lean) affects a root at distance $R$ only through the long-loop array. Combining the two estimates and summing over the roots gives an energy change at most $C\delta^2$ for a displacement $\delta e_i$ from the reference field.

[The one-dimensional mean value estimate](../KSRefinement/FreeGradient.lean) and the uniform gradient Lipschitz bound now yield $\|\nabla F_B(x)\|_\infty\le C(\delta+\|x\|_\infty)$. A right limit includes $\delta=0$. [The chain rule](../KSRefinement/EnergyGradient.lean) gives
$$
 \nabla E(y)=Dz(y)^*\nabla F_B(z(y))+P_By,\qquad
 P_B\nabla E(y)=P_By.
$$
In particular every stationary point in the chart is in the kernel of $P_B$. [The uniform estimate](../KSRefinement/GradientBox.lean) proves $\|\nabla E(0)\|_\infty\le M\delta$ for sufficiently small plaquette bound on any periodic background. This includes $t=0$ and holds throughout $|t|\le1$. The radius, smoothness domain and $M$ are chosen before both periods and the incoming ratio. The gradient argument does not by itself prove existence of a stationary point.

## Small curvature and the linearized constraint

For a coarse connection $B$, let $L_B(X)$ be the derivative of the hard equation in the free variables at $X$. For each fine output, [the transported lift](../KSRefinement/TwistedSection.lean) $S_B$ first carries the coarse inputs to the tail cell by ordered paths and then uses the scalar section separately in each color. Its output on the cube trees vanishes. It respects translations by whole cells.

[The gauge action](../KSRefinement/ConstraintCovariance.lean) intertwines the exact logarithmic equations. With zero plaquette curvature the tree frame trivializes $B$ on the cover. It may be nonperiodic. [`Flat.twisted_rate`](../KSRefinement/TwistedIdentity.lean) proves $L_B(0)S_B=I$ for every such background.

[Continuity of the partial derivatives](../KSRefinement/ConstraintVariation.lean) uses the product topology on the background, base point and direction. [Compactness on the cover](../KSRefinement/NearFlat.lean) and translation to one root then give [three uniform estimates](../KSRefinement/CoverJacobian.lean). For each grouping and $\epsilon>0$, a sufficiently small common upper bound on plaquette curvature and $\|X\|_\infty$ gives
$$
\|L_B(X)\|_\infty\le M,\qquad
\|L_B(X)-L_B(0)\|_\infty\le\epsilon,\qquad
\|L_B(X)S_B-I\|_\infty\le\epsilon.
$$
Here the inequalities mean bounds on every direction in the unit box. The last estimate concerns a local lift. The orthogonal splitting in (5) uses the [inverse Gram estimate](#orthogonal-right-inverse-for-the-hard-equation) below.

### Higher derivatives of the constraint

[Parameter continuity](../KSRefinement/MixedParameters.lean) uses a local representation by a smooth function of the finite differentiation variables and continuously varying data. [The normalized words](../KSRefinement/ParametricWords.lean) have such a representation near every point where the denominators are nonzero. [The mixed derivatives](../KSRefinement/ConstraintMixed.lean) are obtained by replacing $X$ by $X+\sum t_i Y_i$ and differentiating at zero with respect to each variable once.

[Compactness](../KSRefinement/MixedBounds.lean) of the set of small-curvature backgrounds, base points and unit directions on the cover gives a common bound at one origin. Translation yields it at every output. [The finite-period theorem](../KSRefinement/HardDerivatives.lean) proves, for every grouping $k$, a single $r>0$ such that for every $n$ there is $M_n$ with
$$
  \|D^n C_B(x)\|_{\infty\to\infty}\le M_n,\qquad
  \max_p d(B_p,I)\le r,\quad \|x\|_\infty\le r .
$$
The norm is the multilinear operator norm for the supremum norm in every argument. The constants precede both periods. [Every derivative slot](../KSRefinement/HardSupport.lean) is local. An entry vanishes if any coordinate argument is more than four coarse cells from the output.

### Gram gap on the small-curvature box

[`Flat.small_gram`](../KSRefinement/SmallPlaquetteGram.lean) proves the uniform gap on the actual periodic lattice. For each grouping $k$ there are $r,g>0$ such that, for all positive periods, all periodic $B$ with plaquette gaps at most $r$ and every free $X$ with $\|X\|_\infty\le r$,

$$
L_B(X)L_B(X)^\top\ \ge\ gI .
$$

The proof [restores the tree zeros](../KSRefinement/PeriodicTwist.lean) and [identifies the finite derivative](../KSRefinement/HardJacobian.lean). A nonzero [constraint entry](../KSRefinement/ConstraintRange.lean) is within four coarse cells. The [transported section](../KSRefinement/SectionRange.lean) has finite range depending only on $k$. [Growth in the cell distance](../KSRefinement/CellGrowth.lean) and [exponential row bounds](../KSRefinement/RectangularDecay.lean) control both absolute row and column sums, including at wrapped bonds. For $E=L_B(X)S_B-I$ these sums can both be made at most $1/2$. [Testing on the lift](../KSRefinement/ApproximateGram.lean) gives $g=1/(4AB)$ for positive upper bounds $A,B$ on the two sums for $S_B$. This argument only gives a gap for the constraint Gram matrix. The energy Hessian on the constrained space requires its own comparison.

### Orthogonal right inverse for the hard equation

Write $L=L_B(X)$ and define

$$
G=LL^\top,\qquad R=L^\top G^{-1},\qquad P=RL,\qquad K=I-P .
$$

[`Flat.orthogonal_rows`](../KSRefinement/OrthogonalBounds.lean) gives $r,g,C>0$ and $0<\eta\le 1$ for each fixed grouping $k$. The constants work for every positive pair of periods and every periodic background with plaquette gaps at most $r$, throughout $\|X\|_\infty\le r$. The result includes differentiability of the actual hard equation, $G\ge gI$, $LR=I$, $LKv=0$ and $\|v\|_2^2=\|Kv\|_2^2+\|Pv\|_2^2$. For each of $G^{-1},R,R^\top,P,K$ it gives

$$
\sup_i\sum_j \exp(\eta\,d(i,j))\,|A_{ij}|\le C.
$$

Both index sets use [the coarse cell distance](../KSRefinement/CellDistance.lean). [The forward bounds](../KSRefinement/HardRows.lean) give exponent one for $L$ and $L^\top$ with common cost $M$. [The conjugation argument](../KSRefinement/NormalSection.lean) applies at zero shift with $\theta=\min(1,g/(2M^2))$ and $\eta=\theta/2$. Multiplication of the rectangular matrices preserves that exponent. At $X=0$ these are the operators $R_B,P_B,K_B$ of (5).

For any prescribed tolerance, `Flat.difference_rows` gives a smaller box where $L_B(X)-L_B(0)$ and its transpose obey that tolerance at exponent one. This also controls the nonlinear fixed point.

### The nonlinear constraint

[The uniform chart](../KSRefinement/HardChart.lean) fixes $L=L_B(0)$ and $R,K$ as above. Write $F(z)=R(C_B(z)-Lz)$ and $\zeta(z)=z+F(z)$. [Differentiation](../KSRefinement/LiftedDerivative.lean) gives $DF=R(DC_B-L)$ and the exact identity $L\zeta=C_B$. Small curvature and small $\|z\|_\infty$ make the weighted rows of $DF$ and its transpose at most $1/2$. [The inverse estimates](../KSRefinement/LevelChart.lean) give the bound $2$ for both rows and columns of $(I+DF)^{-1}$ at the same exponent. The inverse of $\zeta$ on its image is $2$-Lipschitz.

[Theorem `Flat.hard_solution`](../KSRefinement/HardSolution.lean) chooses $0<d\le r$ before the periods or the background. Suppose $B$ is periodic with plaquette gaps at most $\delta\le d$ and $\|y\|_\infty\le d$. The iteration $z_{n+1}=Ky-F(z_n)$ from $z_0=0$ converges to an interior solution. Among $\|z\|_\infty\le r$ it is uniquely characterized by

$$
Q^{[k]}(U_B(z))=B,\qquad Kz=Ky,
\qquad
\|z\|_\infty\le 2C(\|y\|_\infty+c_k\delta).
$$

Here $Q^{[k]}$ is the actual iterated binary map, $c_k$ comes from the [reference forcing](../KSRefinement/ReferenceBlock.lean), and uniqueness uses just the two equalities. For a flat background, $y=0$ gives $z=0$ even if $B$ has nontrivial holonomy. The solution is $2C$-Lipschitz in the input $y$.

### The smooth inverse and determinants

[The inverse function theorem](../KSRefinement/LevelSmooth.lean) gives a smooth inverse of $\zeta$ near the image of every interior point. Uniqueness identifies it with the inverse chosen on the closed box. [The periodic solution](../KSRefinement/HardSmooth.lean) therefore has differential

$$
D_y z=(I+DF(z))^{-1}K .
$$

Both its weighted rows and columns have bound $2C$. At $y=0$ on any flat background this derivative is $K$. [The Gram determinant and the determinant of $I+DF$](../KSRefinement/LevelDeterminant.lean) are positive. For the latter, the path $I+tDF$ stays invertible for $0\le t\le1$. The negative logarithm of the product of the two determinant factors in (6) is smooth in $y$.

For any measurable subset $S$ of the box, [the full change of variables](../KSRefinement/RectifiedIntegral.lean) gives

$$
\int_S U(C_B(z),z)\,dz
=\int_{\zeta(S)}
   \frac{U(Lu,\zeta^{-1}(u))}
        {\det(I+DF(\zeta^{-1}(u)))}\,du .
$$

There are separate statements for real and extended nonnegative integrands. The latter handles integrability questions without a convention for divergent real integrals. The formula is for fixed $B$.

### Coarea in logarithmic coordinates

[The linear involution](../KSRefinement/ConstraintExchange.lean) $(u,b)\mapsto(Ku+Rb,Lu)$ preserves product Lebesgue measure. Choose $D=G^{-1/2}$. [The normal Gaussian computation](../KSRefinement/NormalGaussian.lean) gives $\|Dv\|_2^2=\|Rv\|_2^2$ and $\det D=(\det G)^{-1/2}$. [The change in the auxiliary variable](../KSRefinement/NormalWindow.lean) uses the [adapted product Gaussian identity](ExternalSources.md). This retains any measurable set $W$ of the independent normal coordinates, including the whole space.

For fixed $B$, write $m$ for the number of scalar constraints and $a$ for a variable in $\mathbb R^m$. For a measurable nonnegative test $U$, [the resulting theorem](../KSRefinement/HardCoarea.lean) is

$$
\Pr_{N(0,tI_m)}(W)\int_S U(C_B(z),z)\,dz =
\int da\int_{Y_a}
\frac{e^{-\|Py\|_2^2/(2t)}\,U(a,z_a(y))}
     {(2\pi t)^{m/2}\sqrt{\det G}\,\det(I+DF(z_a(y)))}\,dy .
$$

Here $Y_a$ is defined by $DLy\in W$ and $Ky+Ra\in\zeta(S)$, and $z_a(y)=\zeta^{-1}(Ky+Ra)$. The [slice identities](../KSRefinement/LevelCoarea.lean) give $C_B(z_a(y))=a$ and $Kz_a(y)=Ky$. For $a=0$ this is exactly the solution of (5) on the retained set. The integral identity averages over $a$. Getting a density at the particular value $a=0$ when the reference field varies with the output requires additional arguments.

### The Haar factor

[The single-link determinant](../KSRefinement/LinkJacobian.lean) is
$$
J(x)=\det D_{v=x}\big[\operatorname{angle}(\operatorname{rotate}(v)\operatorname{rotate}(x)^{-1})\big].
$$
It is smooth and $J(0)=1$. On a small box $1/2<J<2$. The chain rule makes $J(x)\,dx$ [invariant on overlaps](../KSRefinement/LinkOverlap.lean). [Averaging over translations](../KSRefinement/LocalHaarVolume.lean) gives the exact positive normalization $j=cJ$ for the project's probability Haar measure. [The same $j$](../KSRefinement/HaarLinkChart.lean) works for every reference link.

[The array theorem](../KSRefinement/LinkArrayChart.lean) uses the [adapted finite product-density lemma](ExternalSources.md) and the [Lebesgue coordinate permutation](../KSRefinement/ColorVolume.lean). For any finite number of links, the product of the translated Haar measures on the patch pulls back to $\prod_e j(x_e)\,dx$. The negative logarithm of this product is smooth there.

### Evaluation at a moving center

An identity integrated over $a$ determines a density only almost everywhere. To justify evaluating at zero for each choice of the background, [the extension argument](../KSRefinement/CompactChart.lean) uses a continuous test $V$ that vanishes in the outer half of the input box. It multiplies the two determinant factors by $V$ and restores the missing kernel part of the Gaussian with a factor proportional to $\exp(\|Kz\|_2^2/(2t))$. The constant of proportionality is the ratio of the Gaussian normalizations in the output and input dimensions. This function, composed with $\zeta^{-1}$, extends by zero to a bounded continuous function.

[The slice integral](../KSRefinement/SliceGaussian.lean) is now an integral against one fixed Gaussian law of the extended function evaluated at $Ky+Ra$. It is continuous in $a$ and [represents the pushforward](../KSRefinement/SliceDensity.lean) for every nonnegative measurable test. On the overlap of two output patches, the continuous densities agree everywhere by [positivity of Haar measure on open sets](../KSRefinement/MovingDensity.lean). A countable subcover then suffices for equality of the measures.

[The moving-center formula](../KSRefinement/MovingHaar.lean) takes a [geometric patch](../KSRefinement/RegularPatch.lean) at every output, including the condition that all retained preimages of nearby outputs lie in the inner input box. It gives the density for a continuous nonnegative weight vanishing off the retained domain. At the center it divides the slice value at zero by $j(0)$ to the number of coarse bonds. The proof uses no background derivative.

### The regular plaquette cutoffs

[The exact free-link map](../KSRefinement/BlockCoordinates.lean) sends the links left after tree fixing to the actual raw grouped output. [The patch estimates](../KSRefinement/UniformPatch.lean) give radii before both periods. Given a center of small plaquette curvature, every retained input mapping sufficiently close to that center has norm at most one quarter of the input chart radius in the fixed reference coordinates. The proof uses the chord estimate relative to the actual output and then compares the two references. The cutoff introduced to extend the inverse is therefore exactly one on those inputs.

[The continuous case](../KSRefinement/BlockDensity.lean) and [monotone approximation inside the open event](../KSRefinement/OpenApproximation.lean) give [the sharp-cutoff theorem](../KSRefinement/SharpBlock.lean). It states equality of the restricted pushforward and a measure with a measurable [zero-slice density](../KSRefinement/FiberContent.lean) for every nonnegative continuous free-link weight restricted to the fine plaquette event. Both fine and coarse Wilson-cost cutoffs must be small enough for the fixed grouping. The auxiliary variance is arbitrary and positive.

### The trial pushforward

[The tree average](../KSRefinement/TreeWeight.lean) separates the sharp input event, which is invariant along restored trees, from the continuous weight, which is averaged exactly. This requires no symmetry of the trial jets. [Repacking the coarse links](../KSRefinement/SpaceTimeDensity.lean) returns a density over spacetime product Haar measure. For each group length $k$ there are radii $r,d,\sigma>0$ independent of both periods, the input level and the jets. [The uniform disintegration theorem](../KSRefinement/TrialDisintegration.lean) proves
$$
 \operatorname{forward}_{i,j,c}(\operatorname{raw}_{i,b})
 = \operatorname{base}_j\, W_{i,j,b,c},\qquad k=i-j,
$$
for $j\le i$, $2b,2c\le\sigma^2$, positive decay parameter and arbitrary positive auxiliary variance. Here $W$ is the explicit zero-slice density with the averaged trial weight.

[Pointwise finiteness](../KSRefinement/TrialFiber.lean) follows by bounding the sharp integral by the finite continuous-weight slice. Finiteness of the trial measure gives integrability. The real density vanishes off the retained coarse event. For any candidate minimum $E$ and field-independent constant $L$, [the exact residual mass](../KSRefinement/FiberExpansion.lean) is $M(U)=\exp(E(U)/t-L)\,W(U)$ with incoming coupling $t$. This proves the event identity in `Tile.StepData` even before estimating $M$.

[The trace criterion](../KSRefinement/FiberTrace.lean) chooses a common starting level for all the cutoff inequalities over finitely many group lengths. As inputs it takes the shell estimate on the exact $M$, the localization of the coarse Taylor coefficients, the microscopic seed, interaction regularity and control of the observable on successful histories.

## How the proof avoids circularity

**The flat gap comes from a reconstruction identity.** In [`FlatGap.lean`](../KSRefinement/FlatGap.lean), $L$ is the linearized constraint and $C$ is curl. A right inverse of $L$ gives the orthogonal splitting. The identity $FC+JL=I$ gives $v=FCv$ on $\ker L$. Summing the row and column bounds on $F$ gives $\lVert v\rVert_2^2\le AB\lVert Cv\rVert_2^2$. The auxiliary Gaussian has gap one in the complementary directions. The constructor `FlatGeometry.ofPaths` accepts weighted path fillings and support counts.

**The inverse estimate uses a single exponential conjugation.** For a symmetric matrix with gap $g$ and row bound $W$ at exponent $\mu$, choose $0<q\le1$ with $qW\le g/2$. Conjugating by the diagonal weight $e^{q\mu d(i,j)}$ based at a fixed column $j$ costs at most $qW$ in the quadratic form. Testing on the weighted inverse column gives pointwise decay. Summation at $\eta=q\mu/2$ uses the geometric-series bound in [`TorusGrowth.lean`](../KSRefinement/TorusGrowth.lean). For $l$ internal labels one permissible numerator is

$$
 V=\max\left\{1,\ l\left(\frac{2}{1-e^{-\eta/3}}\right)^3\right\}.
$$

**The coefficient induction precedes the nonflat estimate.** The lemma `flat_reserve` supplies twice a working rate from flat quadratic data alone. The compression lemma absorbs fixed polynomial factors for a grouping ratio greater than four. The theorem `JetData.uniform` bounds the finite triangular system using a Gaussian bound, diagonal product bounds, bounded initial coefficients and source bounds on balls of strictly earlier degrees. The theorem `JetPair.uniform` gives the two-cutoff comparison at exponent $1/8$ under additional comparison estimates. For the nonlinear Hessians the allowed forward bound at depth $j$ is polynomial in the sum of the coefficient norms at that depth. The induction bounds this polynomial uniformly.

**Localization loses a fixed fraction of the original gap once.** Normalized tent windows give a quadratic localization error controlled by a second distance moment. On each doubled box, `LocalTerms.near` splits the comparison into short interactions controlled by local Lipschitz estimates and long interactions controlled by their exponential tail. The local reference gauge may depend on the center. One fixed box size and curvature tolerance leave a gap of at least $g_0/2$ at the origin. The two moves in the chart cost at most $g_0/8$ each. The same proof covers the integral average.

**The minimum is constructed without presupposing its existence.** In `Phase.solve`, constant paths first give the origin inverse. A frozen Newton iteration then contracts on a closed sup-norm ball. Derivative identities and the radial Hessian estimates imply quadratic growth, uniqueness and an interior stationary point. Only after constructing it does Lean apply the two-segment estimate at that point and all allowed displacements. The radius and initial gradient threshold are dimension independent.

**Matrix functions preserve the chosen exponent.** The proof integrates the weighted row of the resolvent after diagonalization, using $u=t^2$ for the inverse square root. For the logarithm it uses the nonsingular integrand $(K-I)((1-t)I+tK)^{-1}$ on the unit interval. `Decay.all_functions` yields

$$
\begin{aligned}
\lVert K^{-1/2}\rVert_\eta&\le V/\sqrt{g/2},\\
\lVert K^{1/2}\rVert_\eta&\le WV/\sqrt{g/2},\\
\lVert\log K\rVert_\eta&\le (W+1)\max\{1,V/\min(1,g/2)\}.
\end{aligned}
$$

**The exact Morse identity follows by one-variable calculus.** For the positive square root $S(v)^2=\overline H(v)$, Lean proves

$$
 E(m+v)-E(m)=\tfrac12\lVert S(v)v\rVert_2^2.
$$

**The positive square root has a uniform perturbation estimate.** For positive roots $S,T$ with weighted row bounds $U$ and inverse bounds $D$, the [Sylvester operator](../KSRefinement/Sylvester.lean) $Z\mapsto SZ+ZT$ has gap $2/D$ and weighted row bound $2U$ in the max metric on pairs of coordinates. The [paired inverse](../KSRefinement/UniformRoot.lean) is exponentially summable with constants independent of the periods. Applying it to $S^2-T^2$ gives [a bound on $S-T$](../KSRefinement/PairDecay.lean) in the same type of row norm at a smaller positive exponent. The proof uses the triangle inequality to transfer the exponential weight on the separation of the two indices through the inverse.

**Differentiation of the Morse average is verified.** [Differentiation under the segment integral](../KSRefinement/SegmentIntegral.lean) uses compactness at each fixed volume. The [weighted Lipschitz bound](../KSRefinement/MorseRows.lean) is quantitative and preserves the original Hessian bound on differences, since $2t(1-t)\le 1$ on the segment. [Third derivative symmetry](../KSRefinement/MorseSmooth.lean) interchanges the derivative direction with a Hessian index. The [inverse function theorem for squaring](../KSRefinement/RootSmooth.lean) identifies the chosen positive root as a smooth function of the displacement. Under the hypotheses of [`MorseData`](../KSRefinement/MorseData.lean), the exact differential solves $S\,DS[u]+DS[u]\,S=D\overline H[u]$ and obeys a weighted row estimate linear in $\lVert u\rVert_\infty$.

### The smooth Morse substitution

[`Flat.classical_coordinates`](../KSRefinement/ClassicalCoordinates.lean) fixes two positive radii $r,s$ independent of the periods, ratio and background. At the constructed classical minimum $x$, the map $w(v)=S(v)v$ is smooth and injective on $\|v\|_\infty\le r$. Its image contains $\|w\|_\infty<s$. The proof controls both the row and column sums of $Dw(v)-S(0)$ by a constant times $\|v\|_\infty$ at a uniform positive exponential rate. The key estimate on [the derivative of the root](../KSRefinement/MorseSlots.lean) is

$$
 e^{\rho d(i,j)+2\rho d(i,k)}|DS(v)[e_k]_{ij}|\le C.
$$

Summation over $j$ controls [the correction](../KSRefinement/MorseJacobian.lean) $B(v)u=DS(v)[u]v$. The remaining distance weight controls the sum over $k$ or over $i$. For $D$ bounding the inverse roots in weighted row norm, the [chosen radius](../KSRefinement/MorseWindow.lean) ensures $D\|Dw(v)-S(0)\|_{\rm row}\le 1/2$. The [iteration](../KSRefinement/MorseInverse.lean) $v\mapsto v+S(0)^{-1}(w-w(v))$ from zero converges to the unique inverse for $\|w\|_\infty<s=r/(2D)$. This inverse is smooth on the image of the open ball. Its derivative has weighted rows and columns bounded by $2D$.

The [forward determinant](../KSRefinement/MorseFactor.lean) is positive and satisfies

$$
 \log\det Dw(v)=\tfrac12\log\det H(v)+\log\det(I+S(v)^{-1}B(v)).
$$

The second matrix differs from identity by at most $1/2$ in both weighted norms. [Jacobi's formula](../KSRefinement/DeterminantSlope.lean) gives [the trace identity](../KSRefinement/TraceLog.lean) for the integral

$$
 \mathcal L(A)=\int_0^1 (A-I)(I+t(A-I))^{-1}\,dt,\qquad
 \operatorname{Tr}\mathcal L(A)=\log\det A
$$

when the segment stays invertible. [Both matrices](../KSRefinement/LogRows.lean) have this property and the logarithms have uniform exponential row and column bounds. The exact [sum of diagonal terms](../KSRefinement/MorseTrace.lean) for the forward log determinant is $\sum_i(\mathcal L(H)_{ii}/2+\mathcal L(I+S^{-1}B)_{ii})$. Each term has a volume-independent absolute bound. [Locality of the logarithm](../KSRefinement/LogLocal.lean) uses a two-matrix resolvent identity. Exact agreement of the input matrices on the radius-$M$ box gives an error at the central diagonal entry bounded by a constant times $e^{-\eta M}$. Applying it to fields that agree on a box also requires estimates on the matrices induced by those fields.

### The Gaussian integral and the auxiliary fraction

[`MorseCoordinates.gaussian`](../KSRefinement/MorseChange.lean) changes variables on any measurable subset of the translated ball. Pulling back the centered product Gaussian of variance $t>0$ gives the Lebesgue density

$$
 (2\pi t)^{-|I|/2}\exp(-(E(y)-E(x))/t)\det Dw(y-x).
$$

For $P$ the normal projection and $K=I-P$, [the linear involution](../KSRefinement/ProjectionSwap.lean) sends $(y,z)$ to $(Ky+Pz,Kz+Py)$. It exchanges the two normal components and preserves product Lebesgue measure. When $z$ is an independent Gaussian and the weight of $y$ is a Gaussian in $Py$ times a function of $Ky$, restricting to $\|Py\|_\infty\le r$ retains [exactly the product Gaussian probability](../KSRefinement/WindowFraction.lean) of $\|Pz\|_\infty\le r$. The fraction is the same [in every event](../KSRefinement/WindowEvents.lean) read from the kernel coordinate.

[`MorseCoordinates.overlap`](../KSRefinement/MorseOverlap.lean) gives the measurable recovery map and proves the overlap identity from this splitting, a retained support inclusion, and pointwise equality of the densities. [`MorseData.represents`](../KSRefinement/MorseShell.lean) uses the inverse size estimate and the projection row bound to convert two box inclusions into the hypotheses of the order-five shell comparison. For the physical slice, these premises include the fine plaquette margin in (7) and the global derivative estimates for the extended tilt.

### The sharp slice

For a retained output $B$, [the selected density](../KSRefinement/FiberSelection.lean) reads actual free links in the chart and enforces the strict fine cutoff. [Its normal component](../KSRefinement/FiberSplit.lean) splits off as required by the auxiliary fraction identity, including for sharp input events. The readout has the exact total mass of the normalized Haar fiber, with the coarse chart density at zero divided out.

Write $\delta$ and $\varepsilon$ for bounds on coarse and fine plaquette chord distances. On the entire retained set the [tree comparison](../KSRefinement/SharpRegion.lean) gives $\|z\|_\infty\le C_s\varepsilon$ for the logarithmic free links. Restricting $\|P_By\|_\infty$ to a fixed small window puts $y$ inside the translated Morse domain. [Uniqueness of the hard solution](../KSRefinement/SliceTransfer.lean) identifies the solutions in the Haar and energy charts, even when their radii differ. The artificial inner cutoff in the Haar chart is one there.

For the converse inclusion, suppose all fine plaquettes at the minimum have chord distance at most $\varepsilon/2$. Then a [uniform link Lipschitz estimate](../KSRefinement/BackgroundChange.lean) gives the [inner ball](../KSRefinement/SliceInterior.lean) of radius $\kappa_s\varepsilon$ inside the retained window. [The radii](../KSRefinement/SliceBounds.lean) are chosen before the periods or background. The direct comparison proves the margin if $(12\cdot 2C(L+C_{\rm origin})+1)\delta\le\varepsilon/2$. This condition does not give the gain in (7) when the coarse tolerance is larger. [The shell theorem for this density](../KSRefinement/SliceLaw.lean) isolates the change of variables from the bounds on the perturbation.

### The exact residual

Let $G_J(t)$ be the Gaussian prefactor for the target coordinates and $G_I(t)$ the one for all fine coordinates. Let $a$ be the reciprocal of the output chart density at zero. The [field-independent logarithm](../KSRefinement/SliceExponent.lean) is $L=\log a+\log G_J(t)-\log G_I(t)$. For $z$ the hard solution at $y$, write $H(z)$ for the product of the two constraint factors, $J(z)$ for the input Haar density and $V(z)$ for the tree average evaluated at the reconstructed links. Put $n(y)=\|P_By\|_2^2/2$.

On the sharp region, after multiplication by $\exp(E(x)/t-L)$ the exact fiber integrand is the pulled-back Gaussian density times $\exp(-W(y))$, where

$$
 W(y)=\log\det Dw(y-x)-\log H(z)-\log J(z)
       -\left(\log V(z)+(E(y)-n(y))/t\right).
$$

[This identity](../KSRefinement/SliceIdentity.lean) uses positivity of every factor. [The trial specialization](../KSRefinement/TrialSlice.lean) proves positivity of the Haar average and handles the change of indices between factored and original periods. [The resulting shell statement](../KSRefinement/TrialRepresentation.lean) applies to the exact normalized mass in the trace theorem and bounds both coordinate counts by nine times the fine volume. The next construction supplies a matching smooth perturbation under a color symmetry hypothesis.

### A smooth polynomial on the whole shell

[Common color conjugation](../KSRefinement/TrialSymmetry.lean) of a rooted density suffices for arbitrary local gauge invariance. Every loop based at a fixed root transforms by the same conjugation. Assuming this symmetry for the retained tensors, restoring and integrating the tree links leaves the weight of the tree-fixed configuration unchanged. This hypothesis is separate from the decay estimates on the coefficients.

[Projection to a single loop order](../KSRefinement/LoopProjection.lean) preserves the coefficient norm bound. The action at order zero cancels the classical contribution to $W$. [The remaining powers](../KSRefinement/SlicePolynomial.lean) are $t^j$ for $0\le j<5$, with coefficient the inherited order $j+1$ evaluated on the hard solution. The three logarithms also enter at $j=0$.

Apply a [smooth scalar cutoff](../KSRefinement/CoordinateCut.lean) to each Morse coordinate, then the true inverse Morse map, then these five coefficients. The [choice of radii](../KSRefinement/TrimBounds.lean) is independent of the periods. The cutoff is the identity on the entire retained image, so the polynomial [agrees exactly](../KSRefinement/GlobalTilt.lean) there. The [inverse charts agree in a neighborhood](../KSRefinement/TrimSolution.lean) of each argument used by the extension. Thus [each global coefficient is smooth](../KSRefinement/TrimRegularity.lean) to any prescribed finite order. The uniform absolute derivative row bounds needed for the shell estimate require additional work.

### The physical scales

[The chord radius](../KSRefinement/ShellScale.lean) for the strict cutoff of cost $b$ on a side $N2^i$ satisfies

$$
 \sqrt{2\,\mathrm{width}(N,i,b)}
 = \frac{\sqrt{2b}}{\rho^{49/100}}\,t^{49/100},\qquad t=\rho/(N2^i).
$$

[One shell constant and one threshold](../KSRefinement/SliceScales.lean) work for all grouping lengths through the prescribed maximum and for either input tolerance. The finite minimum is taken over lengths, independently of periods and depth. The [stationary point](../KSRefinement/ShellChart.lean) is chosen independently of the cutoff and agrees with the unique small minimum. The [grouped-step construction](../KSRefinement/ConcreteStep.lean) requires bounds on these specific functions. The [physical trace criterion](../KSRefinement/ConcreteTrace.lean) no longer requires a separate hypothesis identifying the mass with a Gaussian integral.

### Preliminary and repeated plaquette margins

The [exact ratio of chord scales](../KSRefinement/PreliminaryRadius.lean) is $\delta_j(c)/\delta_{j+k}(c)=(2^k)^{49/100}$. At the minimum the direct bound for the fine plaquette distance is $L_k\delta_j(c)$, where $L_k$ is `ShellChart.roughCost`. Choose one $M\ge1$ dominating $2 L_k(2^k)^{49/100}$ for the finitely many preliminary lengths, and set the microscopic cost threshold to $b=M^2c$. Then the [preliminary margin](../KSRefinement/PreliminaryMargin.lean) follows for every short group at sufficiently fine levels, uniformly over time periods and incoming depths.

For a repeated group put $s=2^k$. For a regular interaction with color symmetry, [the minimum curvature theorem](../KSRefinement/NonlinearMargin.lean) gives, for every $\varepsilon>0$, a threshold $\delta_0>0$ such that
$$
  \max_f \mathrm{gap}(U_f)\le
  \bigl(3\,\mathrm{patchCurlCost}\,\mathrm{curlCost}(c)\,s^{-2}+\varepsilon\bigr)\delta
  \qquad (0<\delta\le\delta_0).
$$
Here $c$ is the slab aspect ratio. The threshold is uniform over both periods and all incoming ratios at fixed grouping length. [First choose the radius](../KSRefinement/PlaquetteScale.lean) so the exponential tail times the radius is small. The Taylor tolerance is then chosen at that radius. [The interior proof](../KSRefinement/InteriorPlaquette.lean) combines the patch comparison with the [exact periodic Gaussian minimizer](Gaussian.md#periodic-slab-energy). [Repetition and gauge covariance](../KSRefinement/EquilibriumCurvature.lean) remove the period threshold.

This proves the margin needed from (7) without assigning the manuscript's particular logarithmic rate to the nonlinear remainder. `Tile.SufficientGroup` is the scalar inequality that the leading coefficient above is at most $1/(4s^{49/100})$. It holds for all sufficiently large $k$. Choosing $\varepsilon=1/(4s^{49/100})$ gives the required $\delta/(2s^{49/100})$ fine chord bound. [The resulting trace theorem](../KSRefinement/LocalizedTrace.lean) assumes localization of the rescaled energy, microscopic data at both thresholds, symmetry, interaction regularity and the successful-history estimates.

### Size and derivative rows of the global tilt

The [right inverse](../KSRefinement/SliceCount.lean) gives $|J|\le |I|$ for target and source coordinate counts. The number of roots is at most $2^{3k}|I|$. The [Gram and correction logarithms](../KSRefinement/GramLog.lean) have uniformly bounded diagonal entries at sufficiently small curvature. Their traces control the [log coarea weight](../KSRefinement/CoareaLogBound.lean). The [Haar contribution](../KSRefinement/HaarLogBound.lean) is bounded on a common compact subchart. Combining these estimates with the Morse trace and inherited terms gives [a uniform bound](../KSRefinement/TiltValues.lean) $|v_j(w)|\le D|I|$ for each of the five extended coefficients, globally in $w$.

For the derivative condition it suffices to bound the entries of orders one through ten by $C\exp(-\theta d(i,j))$ for each pair of participating coordinates, allowing repetition. [Splitting this decay](../KSRefinement/ShellRows.lean) gives one factor of rate $\theta/10$ for every coordinate relative to a chosen one. [The recursive row estimate](../KSRefinement/CoordinateRows.lean) sums those factors with a common volume growth constant. [The criterion](../KSRefinement/TiltRows.lean) allows the pair bound to be proved directly on coordinates.

### Interpolation from first derivatives

[The exact decomposition](../KSRefinement/TiltRootSum.lean) separates the input-independent Gram logarithm from the functions of Gaussian coordinates. The remaining [roots](../KSRefinement/TiltRoot.lean) are diagonal entries in the Morse and constraint logarithms, single-link Haar terms and rooted trial densities. Their positions have uniform exponential volume growth.

Suppose a summand at $z$ has a first derivative in coordinate $i$ bounded by $A\exp(-\theta d(i,z))$, and all its coordinate derivatives through order eleven have unweighted bound $B$. [Two applications of the mean value theorem](../KSRefinement/CoordinateInterpolation.lean) with step $s=\exp(-\theta d(i,z)/2)$ bound a further derivative by $(2A+B)s$. [Iteration and symmetry](../KSRefinement/AnchoredDerivative.lean) give decay in any one chosen index through order ten. [Splitting and summing](../KSRefinement/AnchoredSum.lean) then give a two-coordinate bound for the full sum. [The resulting criterion](../KSRefinement/TiltInterpolation.lean) is uniform in the periods. The criterion requires first-derivative decay and unweighted bounds for all the actual summands.

[The componentwise cutoff](../KSRefinement/TrimJacobian.lean) has a diagonal Jacobian. For the [reconstruction maps](../KSRefinement/GlobalJacobian.lean) from the full Gaussian variable to $y$ and then $z$, Lean proves global smoothness and uniform exponential rows and columns of both Jacobians. In particular, if $C_u$ bounds the derivative of the scalar cutoff and $D$ is the inverse root bound, the [response of a fine link coordinate](../KSRefinement/JacobianDecay.lean) satisfies

$$
 |\partial_i z_j(w)|\le (2C)(2D C_u)e^{-\min(\eta,\rho)d(i,j)}
$$

for every $w$, with $C,\eta$ from the hard chart and $\rho$ the Morse decay rate.

[The chain rule with exponential columns](../KSRefinement/RootChain.lean) transfers decay of a scalar density to these coordinates. [The reconstructed field](../KSRefinement/ShellReconstruction.lean) stays inside the chart where the clipped and true inherited interactions agree. This proves the required first-derivative decay for [each inherited term](../KSRefinement/InheritedSensitivity.lean). For [each Haar term](../KSRefinement/HaarSensitivity.lean), a compact bound on the single-link logarithm and the three derivatives of one reconstructed link give the same conclusion. The estimates for the determinant terms are given [below](#locality-of-the-logarithms).

### Higher derivatives of matrices

[Pointwise bounds](../KSRefinement/AtBound.lean) control the Fréchet norms of orders zero through $n$ at a point. The bound for a product of two scalar functions is $2^n A B$. Composition with an inner map bounded by $A$ and an outer map bounded by $B$ costs $n! B\max(1,A)^n$. A maximum-norm target admits the same bound as its individual components.

For [matrix entries](../KSRefinement/MatrixJet.lean), suppose all these norms are bounded by $A e^{-\alpha d(i,j)}$ and $B e^{-\beta d(j,k)}$. Put $\theta=\min(\alpha,\beta)/2$. If $V(\theta)$ bounds the exponential sum over $j$, the product has entry bounds $2^n A B V(\theta)e^{-\theta d(i,k)}$. [A common choice](../KSRefinement/KernelCost.lean) of $V$ works for fine and coarse labels and all periods at fixed grouping length.

[The inverse estimate](../KSRefinement/InverseJet.lean) needs only a nonsingular determinant and exponential rows of the inverse at the base point, in addition to the input matrix bounds. Differentiating $M M^{-1}=1$ gives $D_u M^{-1}=-M^{-1}(D_u M)M^{-1}$. Induction gives positive decay at each fixed finite order, with no uniformity in the derivative order claimed.

### Uniform derivatives of the hard solution

[The chart choice](../KSRefinement/HardJet.lean) in `Tile.adequate_chart` restricts the Haar patch to the common radius of the hard-map estimates. This restriction is possible at each grouping length for every regular interaction. It precedes the choice of the cutoff, periods, ratio and background.

In the resulting open ball $\|y-x\|_\infty<2D u$ about the minimum, write $z$ for the solution and $K=1-RL$ for the kernel projection. Its Jacobian is
$$
 D_y z = (1+R(D_z\mathrm{hard}-L))^{-1} K .
$$
The derivative of the hard map has range four throughout a neighborhood, so all its derivatives have this same entry support. The inverse estimate above applies to the square matrix in parentheses. [Implicit differentiation](../KSRefinement/ImplicitJet.lean) and the [application to the actual solution](../KSRefinement/SolutionJet.lean) give uniform maximum-norm bounds for $z$ and exponential entry bounds for its Jacobian and the square matrix through every fixed finite order. The open ball contains every input produced by the smooth cutoff.

### Constrained Hessian and Morse average

[The free energy estimates](../KSRefinement/SlotJet.lean) put arbitrary unit directions in the remaining derivative slots after fixing one gradient index or two Hessian indices. For the pullback by $z(y)$, the extra second derivative term has entries
$$
 \sum_\ell (\partial_\ell F)(z(y))\,\partial_i\partial_j z_\ell(y).
$$
[Symmetry](../KSRefinement/HessianJet.lean) bounds the derivatives of the second factor by the smaller of two exponentials from $\ell$ to $i$ and $j$. Their geometric mean gives enough decay to sum over $\ell$ uniformly. The [constrained Hessian](../KSRefinement/EnergyJet.lean) also contains the ordinary pullback of the free Hessian and the constant projection from the normal penalty.

[The integrated estimate](../KSRefinement/AverageJet.lean) applies to
$$
 H(v)=\int_0^1 2(1-t)\,D^2 E(x+t v)\,dt,\qquad \|v\|_\infty<2D u .
$$
Each derivative inserts a further power of $t$, bounded by one on the unit interval. At each fixed order, both the Hessian and $H$ have exponential entry estimates uniform over all periods, incoming ratios and sufficiently regular backgrounds.

### Higher derivatives of the positive square root

Fix a point $v$, set $T=S(v)$ for $S=\sqrt H$, and let $M(w)=S(w)-T$. Then
$$
 T M(w)+ M(w) T = H(w)-H(v)-M(w)^2.
$$
[The two end terms in the Leibniz formula](../KSRefinement/VanishingJet.lean) vanish at $w=v$. Bounds through order $n$ for $M$ therefore control order $n+1$ of the square. The [fixed Sylvester inverse](../KSRefinement/SylvesterJet.lean) transfers the estimate to $M$, using its exponential rows on pairs of labels. The result gives [exponential entry estimates for $S$](../KSRefinement/RootJet.lean) and [maximum-norm estimates for $v\mapsto S(v)v$](../KSRefinement/ForwardJet.lean) on the same ball, uniform for every fixed finite order.

### Inverse Morse map and global reconstruction

[Interpolation on nested balls](../KSRefinement/InteriorJet.lean) converts a small value bound and a uniform bound through order $n+1$ into spatial decay through order $n$ on a smaller ball. The argument works in arbitrary real normed spaces. [The application to the Morse Jacobian](../KSRefinement/MorseInverseJet.lean) uses a ball of radius $3(2D u)/4$. The smooth cutoff takes values of norm strictly below $3u/4$, so the inverse image of every trimmed argument lies in that ball.

A second application of the matrix inverse and implicit derivative estimates gives uniform bounds through each fixed order for the inverse map on these arguments. [The complete reconstruction](../KSRefinement/GlobalJet.lean) has uniform Fréchet bounds through each fixed order for both $y(w)$ and $z(w)$, for every $w$ in the Gaussian space. This conclusion uses a regular interaction and the chart choice above.

### Haar and inherited summands

The [global derivative bounds](../KSRefinement/DensityJet.lean) follow by composing the reconstruction with the Haar logarithm on a compact subchart and with each clipped inherited density. Together with first-derivative decay, they give the [complete summand estimates](../KSRefinement/DensityControl.lean) for these two families at every fixed order. Thus `Tile.ShellChart.uniform_of_diagonal` needs only the corresponding estimates for the diagonal logarithms.

### Derivatives of the matrix logarithm

[The parameter integral theorem](../KSRefinement/IntervalJet.lean) uses joint smoothness near the integration interval to differentiate under the integral. Compactness supplies local domination for each finite lattice. The quantitative bound uses only the derivatives in the lattice variable at the point under consideration. [Applied to the logarithm](../KSRefinement/LogJet.lean), it gives exponential entry bounds through order $n$ from the matrix estimates through order $n+1$ and the zero-order inverse rows along the entire pencil $1+t(H-1)$.

### Locality of the logarithms

For $P=1+t(H-1)$, [the derivative of the integrand](../KSRefinement/LogSensitivity.lean) is $P^{-1}(D H)P^{-1}$. [Left and right multiplication](../KSRefinement/MatrixSensitivity.lean) preserve a bound that decays from the location of the differentiated variable to the output row. The left multiplier uses weighted rows, and the right multiplier uses column sums. For a Jacobian the required bound follows by interchanging the two differentiations. [The hard-coordinate logarithm](../KSRefinement/CorrectionControl.lean) thus satisfies both the finite-order bound and the derivative decay estimate after substitution of the reconstructed links.

### Uniform shell perturbation

For the two remaining logarithms, [the nonsymmetric factor](../KSRefinement/RemainderJet.lean) is $R=S^{-1}J$, with $S$ the positive root and $J$ the Jacobian of $v\mapsto S(v)v$. Differentiation of $S R=J$ gives $D R=S^{-1}(D J-(D S)R)$. The bounds on the three derivative slots of the average and its root, together with symmetry of the two derivative slots of the Morse map, give the row estimates used for the logarithms.

[The resulting theorem](../KSRefinement/UniformPerturbation.lean) is `Tile.uniform_shell`. For a regular interaction and a fixed grouping length it chooses a chart, a positive curvature threshold and a nonnegative constant $M$ independent of the periods and incoming ratio. At every background below the threshold the five cutoff coefficients satisfy
$$
  |v_j(w)| \le |J_{\rm coord}| M,\qquad
  \mathrm{Rows}_9(\partial_i v_j,M)
  \quad (0\le j<5).
$$
Here $J_{\rm coord}$ is the set of scalar fine coordinates. The recursive absolute row estimate uses one budget for all probes $w$. Color symmetry enters separately when identifying this perturbation with the exact integrand.

**Local changes can have small interior effects even when the matrices do not agree exactly.** Suppose two matrices obey the same inverse estimate and have forward row bounds $C_1,C_2$ at rate $\eta$. Let $\epsilon$ bound the unweighted rows of the difference restricted to both indices inside the radius-$M$ ball about $x$. For $Q=V/(g/2)$, `Controlled.local_change_le` proves

$$
 \sum_z\lvert (K_1^{-1})_{xz}-(K_2^{-1})_{xz}\rvert
 \le Q^2\bigl(\epsilon+(C_1+C_2)e^{-\eta M}\bigr).
$$

## Relation to the main theorem

The constraint Gram matrix and orthogonal splitting are controlled at small curvature. The disintegration of the regular trial integrals is proved. The classical minimum and smooth Morse substitution hold under interaction regularity and a uniform small-curvature condition. The uniform derivative estimates now extend through the nonlinear changes of variables to the full shell perturbation. The interior margin required by (7) holds for sufficiently large groups under root color symmetry. [Localization on the covering lattice](LoopCoefficients.md#localization-on-the-covering-lattice) supplies the comparison of rescaled coefficients. The [physical trajectory](../KSRefinement/PhysicalTrajectory.lean) supplies interaction regularity and the symmetry used above.
