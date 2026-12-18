import KSRefinement.Observe
import KSRefinement.Limit

/-!
# The conditional convergence theorem

The measurable spaces, laws and observables vary with the spatial mesh.
The assumptions below contain no bound on differences of correlations, no
Cauchy property, and no candidate continuum value. Sections 2–9 still have
to supply the specified single-scale data and the successful reconstruction.
-/

noncomputable section
open MeasureTheory Real Filter Topology
namespace KS

/-- A measured observable on each lattice. -/
structure Family where
  Ω : ℕ → Type
  [meas : ∀ n, MeasurableSpace (Ω n)]
  μ : ∀ n, Measure (Ω n)
  prob : ∀ n, IsProbabilityMeasure (μ n)
  F : ∀ n, Ω n → ℝ
  measurable : ∀ n, Measurable (F n)
  unit : ∀ n u, |F n u| ≤ 1

attribute [instance] Family.meas

def Family.correlation (M : Family) (n : ℕ) : ℝ := ∫ u, M.F n u ∂M.μ n

theorem Family.unit_correlation (M : Family) (n : ℕ) : |M.correlation n| ≤ 1 := by
  let := M.prob n
  apply abs_integral_le_integral_abs.trans
  have hi := Comparison.integrable_unit (M.μ n) (M.measurable n) (M.unit n)
  simpa using integral_mono hi.abs (integrable_const (μ := M.μ n) (1:ℝ)) (M.unit n)

/-- For one pair n,m and two common levels i,j, the same map p or q
must be used in comparing the density and the observable. -/
structure PairData (M : Family) (N : ℕ) {P : Parameters} (H : Coefficients P)
    (n m i j : ℕ) where
  p : M.Ω n → M.Ω i
  q : M.Ω m → M.Ω i
  hp : Measurable p
  hq : Measurable q
  law : CoarseData H (n,m) (level N n) (level N i) (M.μ n) (M.μ m) p q
  first : ObservableData P (level N i) (level N j) (M.μ n) (M.F n) (M.F i ∘ p)
  second : ObservableData P (level N i) (level N j) (M.μ m) (M.F m) (M.F i ∘ q)

/-- Fixed parameters and one coefficient system, uniform in the pair of
microscopic cutoffs. The high-level analytic work required in the manuscript
is precisely the construction of these objects. -/
structure Estimates (M : Family) (N : ℕ) where
  P : Parameters
  large_A : 2 ≤ P.A
  H : Coefficients P
  supply : ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ i j,
    Grouped P.k n i → Grouped P.k i j →
    Scales (level N n) (level N i) (level N j) P.K P.T →
    Nonempty (PairData M N H n m i j)

/-- The two proofs of the coarse estimate enter the same observable comparison. -/
structure ComparisonAt (M : Family) (N : ℕ) (P : Parameters) (C : ℝ) (n m i j : ℕ) where
  p : M.Ω n → M.Ω i
  q : M.Ω m → M.Ω i
  hp : Measurable p
  hq : Measurable q
  law : Comparison.tv ((M.μ n).map p) ((M.μ m).map q) ≤
    lawCost P.A C P.c (level N n) (level N i)
  first : ObservableData P (level N i) (level N j) (M.μ n) (M.F n) (M.F i ∘ p)
  second : ObservableData P (level N i) (level N j) (M.μ m) (M.F m) (M.F i ∘ q)

theorem ComparisonAt.compare {M : Family} {N n m i j : ℕ}
    {P : Parameters} {C t : ℝ}
    (D : ComparisonAt M N P C n m i j) (hA : 2 ≤ P.A)
    (ht : TailBound P t)
    (window : TimeWindow P.A P.c (level N i) (level N j) 1000000)
    (hz : t ≤ level N j) (haz : P.A ≤ level N j) (hzy : level N j ≤ level N i) :
    |M.correlation n - M.correlation m| ≤
      2 * lawCost P.A C P.c (level N n) (level N i) +
      obsCost P.A (Stability.amplitude P.A) P.c (level N i) (level N j) +
      obsCost P.A (Stability.amplitude P.A) P.c (level N i) (level N j) := by
  let := M.prob n
  let := M.prob m
  have h := Comparison.comparison (M.μ n) (M.μ m) D.p D.q (M.F n) (M.F m) (M.F i)
    D.hp D.hq
    (Comparison.integrable_unit _ (M.measurable n) (M.unit n))
    (Comparison.integrable_unit _ (M.measurable m) (M.unit m)) (M.measurable i) (M.unit i)
  have ha := D.first.bound ht hz hzy hA haz window (M.measurable n)
    ((M.measurable i).comp D.hp) (M.unit n) (fun u => M.unit i (D.p u))
  have hh := D.second.bound ht hz hzy hA haz window (M.measurable m)
    ((M.measurable i).comp D.hq) (M.unit m) (fun u => M.unit i (D.q u))
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left D.law zero_le_two) ha) hh)

def PairData.atScales {M : Family} {N n m i j : ℕ}
    {P : Parameters} {H : Coefficients P} {C t : ℝ}
    (D : PairData M N H n m i j) (hc : CoeffBound H C) (ht : TailBound P t)
    (hy : t ≤ level N i) : ComparisonAt M N P C n m i j := by
  letI := M.prob n
  letI := M.prob m
  exact ⟨D.p, D.q, D.hp, D.hq, D.law.tv D.hp D.hq hc ht hy, D.first, D.second⟩

theorem PairData.compare {M : Family} {N n m i j : ℕ}
    {P : Parameters} {H : Coefficients P} {C t : ℝ}
    (D : PairData M N H n m i j) (hA : 2 ≤ P.A)
    (hc : CoeffBound H C) (ht : TailBound P t)
    (window : TimeWindow P.A P.c (level N i) (level N j) 1000000)
    (hz : t ≤ level N j) (haz : P.A ≤ level N j) (hzy : level N j ≤ level N i) :
    |M.correlation n - M.correlation m| ≤
      2 * lawCost P.A C P.c (level N n) (level N i) +
      obsCost P.A (Stability.amplitude P.A) P.c (level N i) (level N j) +
      obsCost P.A (Stability.amplitude P.A) P.c (level N i) (level N j) := by
  exact (D.atScales hc ht (hz.trans hzy)).compare hA ht window hz haz hzy

attribute [local irreducible] Stability.amplitude
/-- The same rounded grid, time window and final balance work with either
coarse-law argument. In particular the grouping ratio is independent of m. -/
theorem convergence_of_comparison {M : Family} {N : ℕ} {P : Parameters} {C : ℝ}
    (hc : 0 < C) (hA : 2 ≤ P.A)
    (supply : ∀ t, TailBound P t → ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ i j,
      Grouped P.k n i → Grouped P.k i j →
      Scales (level N n) (level N i) (level N j) P.K P.T →
      level N i < level N n / 64 + P.k * log 2 → t ≤ level N i →
      Nonempty (ComparisonAt M N P C n m i j)) :
    ∃ B : ℝ, Conclusion N M.correlation B P.c := by
  obtain ⟨t, ht⟩ := terminal_threshold P
  let T := max P.T (max t P.A)
  have sc := choose_scales_rounded N P.k P.hk P.K T P.hK
  have bal := (level_top N).eventually
    (balance (B := Stability.amplitude P.A) (K := P.K) (T := T) P.hA (Stability.amplitude_pos P.hA) hc P.hc)
  have hC : 0 < totalConst P.A C := by
    have : 0 < P.A := zero_lt_one.trans_le P.hA
    unfold totalConst
    positivity
  refine ⟨totalConst P.A C, PairBound.finish ?_ hC P.hc⟩
  have window := (level_top N).eventually
    (time_window (K := P.K) (T := T) P.hA P.hc 1000000)
  filter_upwards [sc, bal, supply t ht, window] with n hsc hb hs hw m hnm
  obtain ⟨i, j, hi, hj, h, hr⟩ := hsc
  have hT := max_le_iff.mp h.large
  obtain ⟨htj, haj⟩ := max_le_iff.mp hT.2
  have h' : Scales (level N n) (level N i) (level N j) P.K P.T :=
    { h with large := hT.1 }
  obtain ⟨D⟩ := hs m hnm i j hi hj h' hr (htj.trans h.order)
  exact (D.compare hA ht (hw _ _ h) htj haj h.order).trans (hb _ _ h)

/-- Quantitative Cauchy convergence and a bound relative to the limit.
The finer cutoff m is unrestricted above, even when the two levels do not
differ by an integer number of ordinary blocking groups. -/
theorem convergence {M : Family} {N : ℕ} (E : Estimates M N) :
    ∃ C : ℝ, Conclusion N M.correlation C E.P.c := by
  obtain ⟨C, hc⟩ : ∃ C, CoeffBound E.H C := E.H.log_bound
  apply convergence_of_comparison hc.1 E.large_A
  intro t ht
  filter_upwards [E.supply] with n hs m hnm i j hi hj h _ hy
  exact (hs m hnm i j hi hj h).map (fun D => D.atScales hc ht hy)

end KS
