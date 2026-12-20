# Real-time thermal Wilson loops

[Theorem 1.2 in the paper](../paper/sections/01-model.tex#L165) is [`KS.RealTime.theorem_real_time`](../KSRefinement/RealTime.lean#L38). It proves (RT) from the physical data alone. The research note `KS_real_time.tex` stated a conditional comparison in its equation (1). [Section 11](../paper/sections/11-euclidean.tex) now derives the required Euclidean estimates and [Section 12](../paper/sections/12-real-time.tex) proves the ordered comparison and convergence to a single continuous function. The notes below identify the steps where the checked proof takes a different route.

## Statement and conventions

Fix $G,L,\beta,a_0>0$ and a positive integer $N=L/a_0$. Write $a_n=a_0/2^n$, $H_n=H_{a_n}$ and $C_n=\mathcal C_{a_n}$ in the notation of the paper. The family `γ : Fin m → KS.Wilson.Rectangle` specifies the order of the operators. The real times `t : Fin m → ℝ` may occur in any order and may coincide. Each loop's spatial flow time is part of its rectangle and is independent of $t$.

[`timeTrace_formula`](../KSRefinement/RealTime.lean#L24) expands `timeTrace p γ n b d t` into the numerator and denominator diagonal sums for

```math
C_n(\mathbf t)=
\frac{\operatorname{Tr}\left(e^{-\beta H_n}
\prod_{j=1}^m\bigl(e^{i t_j H_n} A_{j,n} e^{-i t_j H_n}\bigr)\right)}
{\operatorname{Tr}(e^{-\beta H_n})}.
```

The [spectral unitary](../KSRefinement/RealTime/Diagonal.lean) `U t` acts by $e^{-itE}$. Thus each insertion uses `U (-t) * A * U t`. The Hamiltonian spectrum, physical Hilbert space, Gibbs operator and loop multiplication operators come from the [same model as at equal time](ModelAudit.md). [Both sums converge](../KSRefinement/RealTime/Physical.lean) independently of the orthonormal bases `b` and `d`. The denominator is real and strictly positive.

There is a single continuous complex function $v$ of the $m$ real times, with $|v|\le 1$. For each horizon $H\ge0$ there exist $C,c>0$ and $n_0$ such that for all $n'\ge n\ge n_0$,

```math
\sup_{\mathbf t\in[-H,H]^m}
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

<details>
<summary>Checking the exact displayed bound (RT) in Lean</summary>

The public theorem bounds the two suprema separately with the same constants. To obtain the form printed in the paper, apply `max_le` to the pointwise estimates at the same tuple, then take the supremum. The argument includes the empty family and the box with $H=0$.

```lean
import KSRefinement.RealTime
open KS KS.RealTime Real Filter
variable {N m : ℕ} [NeZero N] (p : PhysicalParameters N)
theorem displayRT (γ : Fin m → Wilson.Rectangle) :
    ∃ v : (Fin m → ℝ) → ℂ, Continuous v ∧ (∀ t, ‖v t‖ ≤ 1) ∧
    ∀ H : ℝ, 0 ≤ H → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ,
      ∀ n ≥ n₀, ∀ n' ≥ n, ∀ b d : Basis p.model n, ∀ b' d' : Basis p.model n',
      (⨆ t : {s : Fin m → ℝ | ∀ j, |s j| ≤ H},
        max ‖timeTrace p γ n b d t - timeTrace p γ n' b' d' t‖
            ‖timeTrace p γ n b d t - v t‖) ≤
          C * exp (-c * (log^[1 + m / 2] (p.L / (p.a₀ / 2^n))) ^ (1/100000000000:ℝ)) := by
  refine ⟨RealTime.limitValue p γ, continuous_limit p γ, limit_unit p γ, ?_⟩
  intro H hH
  obtain ⟨C,c,hC,hc,n₀,hh⟩ := trace_bound p γ hH
  refine ⟨C,c,hC,hc,n₀,?_⟩
  intro n hn n' hn' b d b' d'
  obtain ⟨hp,hl⟩ := hh n hn b d
  exact Real.iSup_le (fun t => max_le (hp n' hn' b' d' t t.property) (hl t t.property))
    (mul_nonneg hC.le (exp_pos _).le)
#print axioms displayRT
```

</details>

## Proof map

The first column refers to the revised paper. The second uses equation numbers from `KS_real_time.tex` so the table can also be read with the earlier note. The names below are in `KS.RealTime` except where a different namespace is shown. In grid lemmas the natural number `T` counts the initial Euclidean time cells. The physical time step is $\beta/(T2^n)$. The main theorem does not require a choice of `T`.

| Paper | Note | Lean entry point | Content |
| --- | --- | --- | --- |
| §11.1 | (2) | [`euclidean_formula`, `euclidean_trace`](../KSRefinement/RealTime/FullTransfer.lean) | Exact normalized trace and convergence of every numerator diagonal. Each list entry gives the insertion and the number of time steps **before** it. Use zero for the first gap. Repeated slices and total elapsed time $\beta$ are allowed. |
| §11.2 | (3) | [`Samples.compare`](../KSRefinement/RealTime/Samples.lean), [`common_expectations`](../KSRefinement/RealTime/CommonGrid.lean) | Telescope the chosen factors, use one comparison of the blocked laws and translate the single-loop estimate to each retained slice. One common grid works for all finer lattices. |
| §11.3, (11.4)–(11.5) | (4)–(5) | [`KS.Reconstruction.retained_time`](../KSRefinement/RealTime/TimeStep.lean), [`KS.Tile.Route.time_match_uniform`](../KSRefinement/RealTime/TimeMatch.lean) | Bound time differences in one spacetime representative, and apply the original fluctuation bounds to both shifted readouts. |
| Proposition 11.1 | (6) | [`increment_bound`](../KSRefinement/RealTime/Increment.lean#L52) | For every sufficiently large initial cell count, bound the mean absolute increment by $2\exp(-c[\log(\beta/u)]^\kappa)$ for all sufficiently short positive grid separations, at every level and starting slice. |
| (12.2) | (7) | [`Ensemble.spectral_deficit`, `Ensemble.deficit_mono`](../KSRefinement/RealTime/Positivity.lean) | Pair opposite energy transfers, cancel equal energies, and prove positivity and monotonicity up to $\beta/2$. |
| (12.3)–(12.5) | (8)–(9) | [`Ensemble.displacement`](../KSRefinement/RealTime/Displacement.lean), [`twoPoint_bound`](../KSRefinement/RealTime/TwoPointComparison.lean#L119) | Prove the $2\sqrt{D_A(u)}$ estimate and a separate two-point comparison for $\lvert t\rvert\le 2H$. |
| (12.6) | (10) | [`thermal_gaps`](../KSRefinement/RealTime/Physical.lean#L94), [`System.gapVector`](../KSRefinement/RealTime/System.lean) | Express the ordered trace using the signed consecutive time differences on the space of square-summable columns. |
| (12.9) | (11) | [`Transfer.word_displacement`](../KSRefinement/RealTime/Reflection.lean#L76) | The squared error on a reflected word of length $k$ is bounded by $2k\omega(u)+k\omega(2u)$. |
| Lemma 12.1 | (12) | [`Sampling.endpoint_samples`](../KSRefinement/RealTime/EndpointSamples.lean#L85) | Approximate both end vectors using the same Euclidean nodes and coefficients on every system. |
| (12.12) | (13) | [`Sampling.total_error`](../KSRefinement/RealTime/SampleError.lean#L68) | Each new error is multiplied only by costs of earlier interpolation steps. |
| §§12.4–12.5, (RT) | (1), §6 | [`Sampling.ordered_samples`](../KSRefinement/RealTime/SampleRate.lean#L60), [`refinement`](../KSRefinement/RealTime/SampleResult.lean#L16), [`Refines.both`](../KSRefinement/RealTime/Limit.lean) | Insert the backward choice of degrees, obtain the iterated logarithms and pass the same error to the limit. |

### Time regularity

The [single-slice estimates](../KSRefinement/RealTime/Slice.lean) allow a fine slice at any offset. The proof uses the Gaussian estimates before restricting to successful histories. A union bound suffices for the two slices. The retained field is controlled by its spacetime first differences and contractivity of spatial heat evolution.

For the nonlinear step the proof compares both fine slices with the same coarse field at time zero. [`time_pair_data`](../KSRefinement/RealTime/TimePair.lean) combines the temporal heat discrepancy with the original spatial one. [`offset_histories`](../KSRefinement/RealTime/TimeHistories.lean) uses the Wilson-flow comparison on the resulting fields. [`fine_increments`](../KSRefinement/RealTime/OffsetCost.lean) transfers the two errors to the physical law and applies the triangle inequality. The [auxiliary scale](../KSRefinement/RealTime/TimeScale.lean) is chosen from $u$ independently of the common grid in (11.2). An auxiliary level has logarithmic inverse mesh near $(-\log u)/2$ in fixed units. The paper absorbs the constant $\log\beta$ at this step. One comparison cell at the resulting coarser scale covers the offset. Both fine slices are compared to that cell’s time-zero slice before applying the triangle inequality. This permits offsets between retained slices.

### The common-sample proof used by the main theorem

[`Transfer.data`](../KSRefinement/RealTime/Reflection.lean#L145) assembles the transfer identities, scalar comparisons and increments. [`transfer_pair`](../KSRefinement/RealTime/Transfer.lean) reads two short arcs in opposite directions on a common time circle. [`Ensemble.vec_acts`](../KSRefinement/RealTime/EuclideanWords.lean) proves the domain conditions for Euclidean evolution using a strictly positive remaining heat time. The energy differences may have either sign.

Choose $4mD<\beta$ with $2D$ on every sufficiently fine grid. [The construction](../KSRefinement/RealTime/Spacing.lean#L50) takes $2D$ to be a fixed earlier time step. A remaining positive heat time justifies every Euclidean action. Norms at zero and $2D$ control the entire open strip, including both signs of the energy transfer.

Lemma 12.1 derives the estimate of (12) in the note by interpolation and Hahn–Banach. The finite Blaschke construction in the note is unnecessary. Here $N$ denotes the sample count. The [nodes](../KSRefinement/RealTime/Nodes.lean) are grid points in $[D/3,2D/3]$ with separation at least $D/(6N)$. Three steps produce the universal linear combination.

1. Bound the [cardinal polynomials](../KSRefinement/RealTime/Cardinal.lean) of the rounded nodes. Subtract their interpolant and use the resulting zeros to [control a fixed interior disk](../KSRefinement/RealTime/Interior.lean).
2. Use a [rectangle followed by an annulus](../KSRefinement/RealTime/SamplePropagation.lean#L59) to propagate smallness to $u+it$. The suppression exponent is proportional to $Nu$, uniformly for bounded $|t|$.
3. [Extend the evaluation functional by Hahn–Banach](../KSRefinement/RealTime/SampleCoefficients.lean#L60) on the graph of the sampling map. This chooses coefficients before either system or vector. [Test against the vector error](../KSRefinement/RealTime/SampleVectors.lean#L16) and [round $u$ on the scale $N^{-1/2}$](../KSRefinement/RealTime/SampleScale.lean). The coefficient sum is at most $e^{41N}$. The final vector estimate includes the displacement in (12.9).

[`Formula.compare`](../KSRefinement/RealTime/PairSamples.lean) controls the simultaneous error before expanding the sums, including conjugation of the left coefficients. In (12.12) the coefficient for the $j$-th error is $6\exp(82\sum_{i<j}N_i)$. The [list of sample counts](../KSRefinement/RealTime/SampleDegrees.lean) starts at the outermost pair. The proof chooses its entries in reverse order, beginning with $\lfloor x^{\kappa/2}\rfloor$ for $x=\log(L/a_n)$, then replacing $x$ by the logarithm of the count just chosen. The [rate proof](../KSRefinement/RealTime/SampleRate.lean#L47) bounds the total error after $\lfloor m/2\rfloor$ steps. Strong continuity at fixed mesh and uniform convergence on each time box give the continuous limit. The all-finer comparison passes directly to the limit without a summability assumption.

### Independent checks of the continuation

[`direct_refinement`](../KSRefinement/RealTime/Result.lean#L19) proves the same refinement estimate for arbitrary fixed $m$ by direct scalar continuation. The middle operator stays fixed and contractive. [Schwarz's lemma and two rectangle bounds](../KSRefinement/RealTime/Grid.lean) propagate the grid error one variable at a time while the first variable remains inside the strip. [Both regulators are removed together](../KSRefinement/RealTime/Endpoints.lean) using (12.9). For an incoming error $C\exp(-c x^\kappa)$, the [regulator choice](../KSRefinement/RealTime/Regulator.lean) takes a grid time of order $x^{-\kappa/4}$. The [induction](../KSRefinement/RealTime/Continuation.lean#L109) loses one logarithm per pair.

For $m=2$ the spectral proof evaluates the [complex-time trace](../KSRefinement/RealTime/TwoPointTrace.lean) on the entire closed strip, including both boundaries. [`twoPoint_thermal`, `twoPoint_grid` and `deficit_grid`](../KSRefinement/RealTime/TwoPointGrid.lean) identify its real-time value, its Euclidean samples and the half mean squared change. Equations (12.2) and (12.3) then control removal of the regulator. The proof of `twoPoint_bound` uses a single complex variable and avoids both general inductions.

The conclusion concerns dyadic refinement at fixed physical parameters and positive spatial flow times. It does not construct a continuum Hamiltonian or address the optional research proposals in §7 of the note. The sharper rate and summability estimates in the [equal-time proof](Comparison.md) apply on the diagonal.

## Verification

From the Lean project root with the dependencies installed, run

```sh
bash verify.sh
bash paper/verify.sh
```

The [project verifier](../verify.sh) checks the import inventory, builds the library, audits transitive dependencies and replays the compiled declarations in a fresh Lean kernel environment. The [real-time audit](../RealTimeAudit.lean) then checks the physical sign and order, the spectral specialization, the equal-time diagonal, the endpoint at $\beta$, the logarithm counts and the quantifiers in Lemma 12.1. It checks the dependencies of all three proofs and verifies that each is independent of the optional response estimates in §11 of the archived draft. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

To run just the real-time audit after a build, use `lake env lean -DwarningAsError=true RealTimeAudit.lean`. The [index](Correspondence.md) distinguishes the dependency sets of the two paper theorems. The [kernel checks](KernelChecks.md) cover the full library, including both alternative continuation arguments.
