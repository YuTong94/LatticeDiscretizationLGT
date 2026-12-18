import KSRefinement.Rate

/-!
# From uniform comparisons to (P), the continuum value and connected functions
-/

noncomputable section
open Real Filter Topology
namespace KS

/-- The tail quantifier is uniform in the finer level m. -/
def PairBound (N : ℕ) (F : ℕ → ℝ) (C c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m →
    |F n - F m| ≤ C * modulus c (level N n)

/-- The conclusion includes a rate of convergence to a fixed real number. -/
structure Conclusion (N : ℕ) (F : ℕ → ℝ) (C c : ℝ) : Prop where
  C_pos : 0 < C
  c_pos : 0 < c
  comparison : PairBound N F C c
  cauchy : CauchySeq F
  limit : ∃ v : ℝ, Tendsto F atTop (𝓝 v) ∧
    ∀ᶠ n : ℕ in atTop, |F n - v| ≤ C * modulus c (level N n)

theorem PairBound.finish {N : ℕ} {F : ℕ → ℝ} {C c : ℝ}
    (h : PairBound N F C c) (hC : 0 < C) (hc : 0 < c) :
    Conclusion N F C c := by
  have hm : Tendsto (fun n => C * modulus c (level N n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! ((modulus_tendsto hc).comp (level_top N)).const_mul C
  have cau : CauchySeq F := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n, h₁, h₂⟩ := (h.and (hm.eventually (gt_mem_nhds hε))).exists
    refine ⟨n, fun m hnm => ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact (h₁ m hnm).trans_lt h₂
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨hC, hc, h, cau, v, hv, ?_⟩
  filter_upwards [h] with n hn
  have lim : Tendsto (fun m => |F n - F m|) atTop (𝓝 |F n - v|) :=
    (tendsto_const_nhds.sub hv).abs
  exact le_of_tendsto lim ((eventually_ge_atTop n).mono hn)

/-- Explicit quantifier order and physical units for both displayed estimates in §1.3. -/
theorem Conclusion.physical {N : ℕ} {F : ℕ → ℝ} {C c L a₀ : ℝ}
    (h : Conclusion N F C c) (hL : 0 < L) (ha : 0 < a₀) (hgrid : L / a₀ = (N : ℝ)) :
    ∃ v : ℝ, Tendsto F atTop (𝓝 v) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let a := a₀ / 2 ^ n
      (∀ m ≥ n, |F n - F m| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ))) ∧
      |F n - v| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ)) := by
  obtain ⟨v, hv, hlim⟩ := h.limit
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (h.comparison.and hlim)
  refine ⟨v, hv, n₀, fun n hn => ?_⟩
  have hh := hn₀ n hn
  rw [level_physical N n hL ha hgrid] at hh
  exact hh

/-- Decompose the connected correlation with the same cutoff on all factors. -/
theorem connected_gap (a b p a' b' p' : ℝ) (hb : |b| ≤ 1) (ha' : |a'| ≤ 1) :
    |(p - a*b) - (p' - a'*b')| ≤ |p-p'| + |a-a'| + |b-b'| := by
  rw [show p - a*b - (p' - a'*b') = ((p-p') - (a-a')*b) - a'*(b-b') by ring]
  refine (abs_sub _ _).trans ?_
  apply add_le_add
  · refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha'

theorem modulus_anti {x c d : ℝ} (hx : 0 ≤ x) (h : c ≤ d) :
    modulus d x ≤ modulus c x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (rpow_nonneg hx _))

/-- Constants for the single loops and their product may differ. -/
theorem connected {N : ℕ} {a b p : ℕ → ℝ} {A B P ca cb cp : ℝ}
    (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1)
    (fa : Conclusion N a A ca) (fb : Conclusion N b B cb)
    (fp : Conclusion N p P cp) :
    Conclusion N (fun n => p n - a n * b n) (P+A+B) (min cp (min ca cb)) := by
  apply PairBound.finish _ (add_pos (add_pos fp.C_pos fa.C_pos) fb.C_pos)
    (lt_min fp.c_pos (lt_min fa.c_pos fb.c_pos))
  filter_upwards [fa.comparison, fb.comparison, fp.comparison,
    (level_top N).eventually (eventually_ge_atTop 0)] with n han hbn hpn hn m hnm
  refine (connected_gap _ _ _ _ _ _ (hb n) (ha m)).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add
    ((hpn m hnm).trans (mul_le_mul_of_nonneg_left (modulus_anti hn (min_le_left ..)) fp.C_pos.le))
    ((han m hnm).trans (mul_le_mul_of_nonneg_left
      (modulus_anti hn ((min_le_right ..).trans (min_le_left ..))) fa.C_pos.le)))
    ((hbn m hnm).trans (mul_le_mul_of_nonneg_left
      (modulus_anti hn ((min_le_right ..).trans (min_le_right ..))) fb.C_pos.le))

end KS
