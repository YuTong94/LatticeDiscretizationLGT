# The interacting theory at fixed lattice spacing

The entry point is [`PhysicalExistence.lean`](../KSRefinement/PhysicalExistence.lean). Given positive period, spacing, inverse temperature and coupling, with a positive integral spatial side count equal to period divided by spacing, `KS.PhysicalParameters.model` supplies the full dyadic sequence. The theorem `KS.PhysicalParameters.exact_trace` proves positivity of the partition trace and the Euclidean identity for any positive time subdivision. It has no spectral, heat or multiscale hypotheses. The Wilson flow is the one solved in [`WilsonODE.lean`](../KSRefinement/WilsonODE.lean).

The [physical-model audit](ModelAudit.md) checks the matrix generators, plaquette and flow normalizations, the trace sums and the input quantifiers. [The equal-time](../KSRefinement/PaperStatement.lean) and [real-time](../KSRefinement/RealTime.lean) statements present these inputs without an assumed spectrum or transfer law.

## Spectrum

The names in this section are relative to `KS.Hamiltonian.Poly`, except for the abstract operator theory in `KS.Graded`.

1. [`Words.lean`](../KSRefinement/Words.lean), [`WordRank.lean`](../KSRefinement/WordRank.lean) and [`PolynomialCore.lean`](../KSRefinement/PolynomialCore.lean) give a dense polynomial core in the complex space of square-integrable functions on the product of unit quaternions. The degree cutoff at d has dimension at most (1 + d) raised to four times the number of links. The proof uses real quaternion coordinates, Stone–Weierstrass and full support of product Haar measure.
2. [`Parts.lean`](../KSRefinement/Parts.lean) proves integration by parts along each of the three axes on each link. [`LinkCasimir.lean`](../KSRefinement/LinkCasimir.lean) and [`LeadingDegree.lean`](../KSRefinement/LeadingDegree.lean) compute the electric action modulo terms of lower degree. For a word with multiplicities nₑ its leading coefficient is G/8 times the sum of nₑ(nₑ+2). [`ElectricGap.lean`](../KSRefinement/ElectricGap.lean) tests a finite-dimensional eigenvector on a word of the first degree where the pairing is nonzero. This removes the lower-degree terms and yields coercivity outside each cutoff.
3. [`LatticeOperator.lean`](../KSRefinement/LatticeOperator.lean) identifies the polynomial action with the original differential expression. Multiplication by the magnetic energy is bounded, nonnegative and raises degree by at most four. [`Graded.lean`](../KSRefinement/Graded.lean) and [`Resolvent.lean`](../KSRefinement/Resolvent.lean) prove dense range of the shift by one and construct its compact inverse. [`Realization.lean`](../KSRefinement/Realization.lean) proves self-adjointness and identifies the closure of the polynomial operator.
4. [`CompactSpectrum.lean`](../KSRefinement/CompactSpectrum.lean) supplies the infinite-dimensional compact spectral theorem used here. [`PhysicalSector.lean`](../KSRefinement/PhysicalSector.lean) identifies the closed gauge-invariant subspace of Haar functions and proves invariance under the resolvent. [`InfiniteSector.lean`](../KSRefinement/InfiniteSector.lean) interpolates in the trace of a single plaquette, giving arbitrarily large independent families even on the one-site torus.
5. [`EigenTail.lean`](../KSRefinement/EigenTail.lean) iterates the cutoff inequality to every inverse power of the degree. [`UniformEvaluation.lean`](../KSRefinement/UniformEvaluation.lean) uses translation and Haar averaging to bound point evaluation by the square root of the dimension. [`SeriesLimit.lean`](../KSRefinement/SeriesLimit.lean) and [`DifferentiatedLimit.lean`](../KSRefinement/DifferentiatedLimit.lean) give uniform convergence of representatives and the first and second link derivatives. [`SpectralExistence.lean`](../KSRefinement/SpectralExistence.lean) constructs `Spectrum` for every positive coupling.

## Heat kernel

* [`SpectralSum.lean`](../KSRefinement/SpectralSum.lean) bounds spectral sums by projecting onto the finite cutoffs. [`UniformSpan.lean`](../KSRefinement/UniformSpan.lean) shows that finite sums of full-space eigenfunctions approximate all continuous functions in sup norm. Repeated application of the shifted operator to a polynomial controls its expansion coefficients.
* [`HeatSeries.lean`](../KSRefinement/HeatSeries.lean) constructs the continuous kernel by an absolutely convergent series for positive time. [`HeatCoordinates.lean`](../KSRefinement/HeatCoordinates.lean) gives pointwise composition. [`HeatGauge.lean`](../KSRefinement/HeatGauge.lean) proves simultaneous gauge invariance using commutation of the resolvent, allowing degenerate eigenspaces.
* [`LinkMaximum.lean`](../KSRefinement/LinkMaximum.lean) and [`HeatMaximum.lean`](../KSRefinement/HeatMaximum.lean) prove the elliptic and parabolic minimum principles. [`HeatContraction.lean`](../KSRefinement/HeatContraction.lean) proves positivity, contraction and strong continuity. [`HeatGenerator.lean`](../KSRefinement/HeatGenerator.lean) approximates the shifted expression f + Hf uniformly, then controls both f and Hf. The result covers every test function in the original `Test` definition, including the right derivative at zero.
* [`RealKernel.lean`](../KSRefinement/RealKernel.lean) proves reality and nonnegativity at every pair of configurations. A zero would propagate to all earlier times by composition and diagonal positivity. [`AnalyticHeat.lean`](../KSRefinement/AnalyticHeat.lean) continues the zero to twice the original time. This makes strict positivity at the original time a transitive relation. [`StrictKernel.lean`](../KSRefinement/StrictKernel.lean) uses openness of its classes and connectedness of the product of spheres to prove strict positivity everywhere.
* [`Identification.lean`](../KSRefinement/Identification.lean) places the full test domain in the operator graph, identifies the physical eigenstates, proves kernel uniqueness at all positive times and proves independence of the trace from the choices in the model.

## Dependence on the lattice

The regularity and summability bounds here concern one fixed lattice. In particular the exponent in the polynomial dimension bound grows with the number of links. These arguments supply the exact microscopic measures to which the comparison must be applied. The required uniform estimates on successive blocked measures are described in [Status.md](Status.md).

## The trace and the product of Wilson loops

[Wilson](../KSRefinement/Wilson.lean) identifies the unit quaternions with the special unitary matrices of size two. The theorem `fundamental_trace` relates the ordinary matrix trace to twice the quaternion real part. The plaquette energy in [Energy](../KSRefinement/Energy.lean) sums one minus this real part over all vertices. The [Hamiltonian](../KSRefinement/Hamiltonian.lean) has coefficients $G/2$ for the electric Casimirs and $4/(Ga^2)$ for multiplication by the plaquette energy. The Wilson equation in `Energy.Solves` uses the Casimir gradient with coefficient $-4/a^2$.

[PhysicalTrace](../KSRefinement/PhysicalTrace.lean) builds the Gibbs operator by spectral expansion on the gauge-invariant subspace. [GibbsTrace](../KSRefinement/GibbsTrace.lean) proves the diagonal sum identities in arbitrary countable Hilbert bases. [WilsonLoopOperators](../KSRefinement/WilsonLoopOperators.lean) then proves the literal operator formula in §1.2.

* `Model.loop_multiplier` identifies a single factor almost everywhere as multiplication by half the fundamental trace of the flowed holonomy.
* `Model.insertionOperator_prod` proves that multiplication by the observable agrees with the product of these operators. All factors use the same configuration. Repeated loops and distinct flow times are allowed.
* `Model.product_trace_ratio` identifies the normalized trace of the resulting operator product with the real spectral correlation, embedded in the complex numbers.

### Real-time products and Euclidean slices

[The physical energy basis](../KSRefinement/RealTime/Physical.lean#L47) defines the strongly continuous unitaries $U(t)$ by $e^{-itE}$. The ordered numerator in [`RealTime.timeTrace_formula`](../KSRefinement/RealTime.lean#L24) is the trace of the Gibbs operator times the product of $U(-t_j)A_j U(t_j)$. Each $A_j$ is the single flowed multiplier above. Boundedness of the product and summability of the Gibbs weights give a [basis-independent complex numerator](../KSRefinement/RealTime/Physical.lean#L79). The partition trace is unchanged.

[`euclidean_trace` and `euclidean_formula`](../KSRefinement/RealTime/FullTransfer.lean#L75) identify the ordered product with heat gaps on a grid with its spacetime expectation. Each entry records the number of Euclidean steps before the insertion. A zero gap repeats a slice and total elapsed time may equal $\beta$. [Section 11](../paper/sections/11-euclidean.tex) compares these expectations across levels. [Section 12](../paper/sections/12-real-time.tex) continues the comparison to real times using a uniform increment bound.

## The limit in §1.3

[`RealTime.theorem_real_time`](../KSRefinement/RealTime.lean#L38) gives a continuous complex limit for any fixed ordered family, uniformly on each bounded real-time box. The bound against every finer level and against the limit has $1+\lfloor m/2\rfloor$ iterated logarithms for $m$ factors. [Common time translations](../KSRefinement/RealTime/Stationarity.lean) leave both the finite correlations and their limit unchanged. On the diagonal these quantities agree with the ones below.

### Equal-time estimates

The equal-time result [PhysicalParameters.spatial_refinement](../KSRefinement/PhysicalSpatialRefinement.lean) applies at every positive integral initial side count. [PhysicalCorrelations](../KSRefinement/PhysicalCorrelations.lean) specializes to the constructed eigenbasis and defines `limitValue` as the limit of the resulting spectral correlations. It proves convergence to that same real number in any sequence of countable bases.

[PhysicalTraceBounds](../KSRefinement/PhysicalTraceBounds.lean) states (P) and the bound against the limit in complex norm. In `PhysicalParameters.theorem_P`, the constants $C,c,n_0$ precede the levels $m\ge n\ge n_0$ and both basis choices. The exponent is $10^{-11}$. The two series of norms are summable by `trace_summable`. `product_refinement` writes the numerator as the Gibbs operator applied to the product of individual multiplication operators.

[PhysicalConnected](../KSRefinement/PhysicalConnected.lean) applies the result to two lists of loops and their concatenation. Their covariance converges to the joint limit minus the product of the individual limits. The error is bounded by the sum of the three separate errors. `PhysicalParameters.connected_refinement` gives the two-loop example of §1.3 with both rates and both summability conclusions.

### Choices of finite-lattice data

[ModelRefinement](../KSRefinement/ModelRefinement.lean) transfers the result to every `Model` with the same prescribed physical data. Kernel uniqueness and trace independence in [Identification](../KSRefinement/Identification.lean) identify its correlation at every level with the one from the physical construction. The resulting `Model.physical_trace_refinement` has no further comparison assumptions.

### Higher connected correlations at equal time

[RefinementAlgebra](../KSRefinement/RefinementAlgebra.lean) proves closure under finite sums and products, retaining the limiting values and the exponent. A convergent real sequence is bounded, so the product estimate follows by adding and subtracting one mixed product. Taking the minimum of the two positive decay constants controls both summands.

For a tuple of $m\ge1$ rectangles, [PhysicalCumulants](../KSRefinement/PhysicalCumulants.lean) uses the usual partition formula
$$
 \sum_{\pi}(-1)^{|\pi|-1} (|\pi|-1)!
   \prod_{B\in\pi} C_n((\gamma_i)_{i\in B}).
$$
The partition is of the positions in the tuple, so repeated observables retain their multiplicities. Within a block the positions occur in increasing order. The theorem `PhysicalParameters.cumulant_refinement` proves both estimates of §1.3 and absolute summability. The limit is the same formula applied to the limiting moments. [CumulantExamples](../KSRefinement/CumulantExamples.lean) checks that the first two cases give the ordinary moment and covariance.
