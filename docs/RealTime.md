# Real-time thermal Wilson loops

[`KS.RealTime.theorem_real_time`](../KSRefinement/RealTime.lean#L38) proves the dyadic real-time comparison in equation (1) of `KS_real_time.tex`. Its inputs are the physical parameters and an ordered family of rectangles with fixed positive spatial flow times. The note states a conditional theorem. The Lean proof derives the Euclidean estimates it uses from the project's finite-lattice, reconstruction and nonlinear flow results.

## Statement and conventions

Fix $G,L,\beta,a_0>0$ and a positive integer $N=L/a_0$. Let $a_n=a_0/2^n$. The family `γ : Fin m → KS.Wilson.Rectangle` specifies the order of the operators. The real times `t : Fin m → ℝ` may occur in any order and may coincide. Each loop's spatial flow time is part of its rectangle and is independent of $t$.

[`timeTrace_formula`](../KSRefinement/RealTime.lean#L24) expands `timeTrace p γ n b d t` into the numerator and denominator diagonal sums for

```math
C_n(\mathbf t)=
\frac{\operatorname{Tr}\left(e^{-\beta H_n}
\prod_{j=1}^m e^{i t_j H_n} A_{j,n} e^{-i t_j H_n}\right)}
{\operatorname{Tr}(e^{-\beta H_n})}.
```

The [spectral unitary](../KSRefinement/RealTime/Diagonal.lean) `U t` acts by $e^{-itE}$. Thus each insertion uses `U (-t) * A * U t`. The Hamiltonian spectrum, physical Hilbert space, Gibbs operator and loop multiplication operators come from the [same model as at equal time](ModelAudit.md). [Both sums converge](../KSRefinement/RealTime/Physical.lean) independently of the orthonormal bases `b` and `d`. The denominator is real and strictly positive.

There is a single continuous complex function $v$ of the $m$ real times, with $|v|\le 1$. For each horizon $H\ge0$ there exist $C,c>0$ and $n_0$ such that for all $n'\ge n\ge n_0$,

```math
\sup_{\max_j |t_j|\le H}
\max\bigl\{|C_n(\mathbf t)-C_{n'}(\mathbf t)|,\,
           |C_n(\mathbf t)-v(\mathbf t)|\bigr\}
\le C\exp\!\left(-c\left[\log^{\circ(1+\lfloor m/2\rfloor)}(L/a_n)\right]^{10^{-11}}\right).
```

The theorem gives the two supremum inequalities with the same constants. Natural division in `1 + m/2` gives two logarithms for $m=2,3$ and three for $m=4,5$. The constants are independent of both meshes, the four trace bases and the time tuple. They can depend on the physical data, loops, product length and horizon. The rate is asymptotic and supplies no practical cutoff.

For a parameter bundle `p`, use [`trace_bound`](../KSRefinement/RealTime/Result.lean#L45) for individual time tuples or [`sup_bound`](../KSRefinement/RealTime/Result.lean#L64) for suprema. The following example includes all basis sequences.

```lean
import KSRefinement.RealTime

open KS KS.RealTime Filter

example {N m : ℕ} [NeZero N] (p : PhysicalParameters N)
    (γ : Fin m → Wilson.Rectangle) (b d : ∀ n, Basis p.model n)
    {H : ℝ} (hH : 0 ≤ H) :
    TendstoUniformlyOn (fun n => timeTrace p γ n (b n) (d n))
      (RealTime.limitValue p γ) atTop {t | ∀ j, |t j| ≤ H} :=
  uniform_trace p γ b d hH
```

[`value_shift` and `limit_shift`](../KSRefinement/RealTime/Stationarity.lean) prove stationarity under a common real-time translation. At any common time, `value_diagonal` and `limit_diagonal` identify the lattice correlation and its limit with the existing equal-time quantities. The result includes single insertions and the empty product.

## Proof map

The names below are in `KS.RealTime` except where a different namespace is shown. In grid lemmas the natural number `T` counts the initial Euclidean time cells. The physical time step is $\beta/(T2^n)$. The main theorem does not require a choice of `T`.

| Note | Lean entry point | Content |
| --- | --- | --- |
| (2) | [`euclidean_formula`, `euclidean_trace`](../KSRefinement/RealTime/FullTransfer.lean) | Exact normalized trace and convergence of every numerator diagonal. Each list entry gives the insertion and the number of time steps **before** it. Use zero for the first gap. Repeated slices and total elapsed time $\beta$ are allowed. |
| (3) | [`Samples.compare`](../KSRefinement/RealTime/Samples.lean), [`common_expectations`](../KSRefinement/RealTime/CommonGrid.lean) | Telescope the chosen factors, use one comparison of the blocked laws and translate the single-loop estimate to each retained slice. One common grid works for all finer lattices. |
| (4)–(5) | [`KS.Reconstruction.retained_time`](../KSRefinement/RealTime/TimeStep.lean), [`KS.Tile.Route.time_match_uniform`](../KSRefinement/RealTime/TimeMatch.lean) | Bound time differences in one spacetime representative, and apply the original fluctuation bounds to both shifted readouts. |
| (6) | [`increment_bound`](../KSRefinement/RealTime/Increment.lean#L52) | For every sufficiently large initial cell count, bound the mean absolute increment by $2\exp(-c[\log(\beta/u)]^\kappa)$ for all sufficiently short positive grid separations, at every level and starting slice. |
| (7) | [`Ensemble.spectral_deficit`, `Ensemble.deficit_mono`](../KSRefinement/RealTime/Positivity.lean) | Pair opposite energy transfers, cancel equal energies, and prove positivity and monotonicity up to $\beta/2$. |
| (8)–(9) | [`Ensemble.displacement`](../KSRefinement/RealTime/Displacement.lean), [`twoPoint_bound`](../KSRefinement/RealTime/TwoPointComparison.lean#L119) | Prove the $2\sqrt{D_A(u)}$ estimate and a separate two-point comparison for $|t|\le 2H$. |
| (10) | [`thermal_gaps`](../KSRefinement/RealTime/Physical.lean#L94), [`System.gapVector`](../KSRefinement/RealTime/System.lean) | Express the ordered trace using the signed consecutive time differences on the space of square-summable columns. |
| (11) | [`Transfer.word_displacement`](../KSRefinement/RealTime/Reflection.lean#L76) | The squared error on a reflected word of length $k$ is bounded by $2k\omega(u)+k\omega(2u)$. |
| (12) | [`Sampling.endpoint_samples`](../KSRefinement/RealTime/EndpointSamples.lean#L85) | Approximate both end vectors using the same Euclidean nodes and coefficients on every system. |
| (13) | [`Sampling.total_error`](../KSRefinement/RealTime/SampleError.lean#L68) | Each new error is multiplied only by costs of earlier interpolation steps. |
| (1), §6 | [`Sampling.ordered_samples`](../KSRefinement/RealTime/SampleRate.lean#L60), [`refinement`](../KSRefinement/RealTime/SampleResult.lean#L16), [`Refines.both`](../KSRefinement/RealTime/Limit.lean) | Insert the backward choice of degrees, obtain the iterated logarithms and pass the same error to the limit. |

### Time regularity

The [single-slice estimates](../KSRefinement/RealTime/Slice.lean) allow a fine slice at any offset. The proof uses the Gaussian estimates before restricting to successful histories. A union bound suffices for the two slices. The retained field is controlled by its spacetime first differences and contractivity of spatial heat evolution.

For the nonlinear step the proof compares both fine slices with the same coarse field at time zero. [`time_pair_data`](../KSRefinement/RealTime/TimePair.lean) combines the temporal heat discrepancy with the original spatial one. [`offset_histories`](../KSRefinement/RealTime/TimeHistories.lean) uses the Wilson-flow comparison on the resulting fields. [`fine_increments`](../KSRefinement/RealTime/OffsetCost.lean) transfers the two errors to the physical law and applies the triangle inequality. The [auxiliary scale](../KSRefinement/RealTime/TimeScale.lean) is chosen from $u$ independently of the common grid in (3).

### The common-sample proof used by the main theorem

[`Transfer.data`](../KSRefinement/RealTime/Reflection.lean#L145) assembles the transfer identities, scalar comparisons and increments. [`transfer_pair`](../KSRefinement/RealTime/Transfer.lean) reads two short arcs in opposite directions on a common time circle. [`Ensemble.vec_acts`](../KSRefinement/RealTime/EuclideanWords.lean) proves the domain conditions for Euclidean evolution using a strictly positive remaining heat time. The energy differences may have either sign.

The proof of (12) uses a different interpolation argument from the finite Blaschke product in the note. Here $N$ denotes the sample count. The [nodes](../KSRefinement/RealTime/Nodes.lean) are grid points in $[D/3,2D/3]$ with separation at least $D/(6N)$. Three steps produce the universal linear combination.

1. Bound the [cardinal polynomials](../KSRefinement/RealTime/Cardinal.lean) of the rounded nodes. Subtract their interpolant and use the resulting zeros to [control a fixed interior disk](../KSRefinement/RealTime/Interior.lean).
2. Use a [rectangle followed by an annulus](../KSRefinement/RealTime/SamplePropagation.lean#L59) to propagate smallness to $u+it$. The suppression exponent is proportional to $Nu$, uniformly for bounded $|t|$.
3. [Extend the evaluation functional by Hahn–Banach](../KSRefinement/RealTime/SampleCoefficients.lean#L60) on the graph of the sampling map. This chooses coefficients before either system or vector. [Test against the vector error](../KSRefinement/RealTime/SampleVectors.lean#L16) and [round $u$ on the scale $N^{-1/2}$](../KSRefinement/RealTime/SampleScale.lean). The coefficient sum is at most $e^{41N}$. The final vector estimate includes the displacement from (11).

[`Formula.compare`](../KSRefinement/RealTime/PairSamples.lean) controls the simultaneous error before expanding the sums, including conjugation of the left coefficients. In (13) the coefficient for the $j$-th error is $6\exp(82\sum_{i<j}N_i)$. The [list of sample counts](../KSRefinement/RealTime/SampleDegrees.lean) starts at the outermost pair. The proof chooses its entries in reverse order, beginning with $\lfloor x^{\kappa/2}\rfloor$ for $x=\log(L/a_n)$, then replacing $x$ by the logarithm of the count just chosen. The [rate proof](../KSRefinement/RealTime/SampleRate.lean#L47) bounds the total error after $\lfloor m/2\rfloor$ steps. Strong continuity at fixed mesh and uniform convergence on each time box give the continuous limit. The all-finer comparison passes directly to the limit without a summability assumption.

### Independent checks of the continuation

[`direct_refinement`](../KSRefinement/RealTime/Result.lean#L19) proves the same refinement estimate for arbitrary fixed $m$ by direct scalar continuation. The middle operator stays fixed and contractive. [Schwarz's lemma and two rectangle bounds](../KSRefinement/RealTime/Grid.lean) propagate the grid error one variable at a time while the first variable remains inside the strip. [Both regulators are removed together](../KSRefinement/RealTime/Endpoints.lean) using (11). For an incoming error $C\exp(-c x^\kappa)$, the [regulator choice](../KSRefinement/RealTime/Regulator.lean) takes a grid time of order $x^{-\kappa/4}$. The [induction](../KSRefinement/RealTime/Continuation.lean#L109) loses one logarithm per pair.

For $m=2$ the spectral proof evaluates the [complex-time trace](../KSRefinement/RealTime/TwoPointTrace.lean) on the entire closed strip, including both boundaries. [`twoPoint_thermal`, `twoPoint_grid` and `deficit_grid`](../KSRefinement/RealTime/TwoPointGrid.lean) identify its real-time value, its Euclidean samples and the half mean squared change. Equations (7) and (8) then control removal of the regulator. The proof of `twoPoint_bound` uses a single complex variable and avoids both general inductions.

The conclusion concerns dyadic refinement at fixed physical parameters and positive spatial flow times. It does not construct a continuum Hamiltonian or address the optional research proposals in §7.

## Verification

From the Lean project root with the dependencies installed, run

```sh
bash verify.sh
lake env lean -DwarningAsError=true RealTimeAudit.lean
```

The [project verifier](../verify.sh) checks the import inventory, builds the library, audits transitive dependencies and replays the compiled declarations in a fresh Lean kernel environment. The separate [real-time audit](../RealTimeAudit.lean) checks the physical sign and order, the spectral specialization, the equal-time diagonal, the endpoint at $\beta$, the logarithm counts and the quantifiers in (12). It checks the dependencies of all three proofs and verifies that each is independent of the optional response estimates in §11 of the equal-time manuscript. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The equal-time proof modules are unchanged. The shared import list [`KSRefinement.lean`](../KSRefinement.lean) registers the added modules as required by the verifier.
