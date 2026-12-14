import KSRefinement.Convergence

/-!
# The coarse law rate and summability

These results retain the stronger polynomial rate for total variation
and give absolute summability of the errors of the observable itself.
-/

noncomputable section
open MeasureTheory Real Filter Topology
namespace KS

/-- The two intermediate levels are chosen independently of the finer cutoff.
At those levels (L1) holds for the same maps that enter the observables. -/
theorem Estimates.L1 {M : Family} {N : ℕ} (E : Estimates M N) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ i j,
      Grouped E.P.k n i ∧ Grouped E.P.k i j ∧
      Scales (level N n) (level N i) (level N j) E.P.K E.P.T ∧
      ∀ m ≥ n, ∃ D : PairData M N E.H n m i j,
        Comparison.tv ((M.μ n).map D.p) ((M.μ m).map D.q) ≤ B * exp (-(level N n)/32) := by
  obtain ⟨C, hc⟩ : ∃ C, CoeffBound E.H C := E.H.log_bound
  obtain ⟨t, ht⟩ := terminal_threshold E.P
  let T := max E.P.T t
  have sc := choose_scales N E.P.k E.P.hk E.P.K T E.P.hK
  have rate := (level_top N).eventually
    (law_polynomial (K := E.P.K) (T := T) E.P.hA hc.1 E.P.hc)
  have hA : 0 < E.P.A := zero_lt_one.trans_le E.P.hA
  have hC : 0 < C := hc.1
  refine ⟨4*E.P.A*(1+C)+2, by positivity, ?_⟩
  filter_upwards [sc, rate, E.supply] with n hsc hr he
  obtain ⟨i, j, hi, hj, h⟩ := hsc
  have hT := max_le_iff.mp h.large
  have h' : Scales (level N n) (level N i) (level N j) E.P.K E.P.T :=
    { h with large := hT.1 }
  refine ⟨i, j, hi, hj, h', ?_⟩
  intro m hnm
  letI := M.prob n
  letI := M.prob m
  obtain ⟨D⟩ := he m hnm i j hi hj h'
  exact ⟨D, (D.law.tv D.hp D.hq hc ht (hT.2.trans h.order)).trans (hr _ _ h)⟩

/-- Summability of the errors gives summability of the changes across levels. -/
theorem Conclusion.absolute_errors {N : ℕ} {F : ℕ → ℝ} {C c : ℝ}
    (h : Conclusion N F C c) (hN : 0 < N) :
    ∃ v : ℝ, Tendsto F atTop (𝓝 v) ∧ Summable (fun n => |F n - v|) ∧
      Summable (fun n => |F n - F (n+1)|) := by
  obtain ⟨v, hv, hlim⟩ := h.limit
  have hs := (summable_modulus N hN h.c_pos).mul_left C
  refine ⟨v, hv, Summable.of_norm_bounded_eventually _ hs ?_,
    Summable.of_norm_bounded_eventually _ hs ?_⟩
  · rw [Nat.cofinite_eq_atTop]
    simpa only [Real.norm_eq_abs, abs_abs] using hlim
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [h.comparison] with n hn
    simpa only [Real.norm_eq_abs, abs_abs] using hn (n+1) (Nat.le_succ n)

end KS
