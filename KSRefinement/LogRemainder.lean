import KSRefinement.AssignedGauge

/-!
# A global quadratic remainder for the cutoff logarithm

Two applications of the mean value inequality give a bound even
away from the logarithm chart. The smallness of the plaquettes will
only be needed for a lower estimate at a single square.
-/

noncomputable section
namespace KS.Axial
open Wilson Hamiltonian
open scoped RealInnerProductSpace

theorem quadratic_remainder {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiff ℝ 2 f) (h₀ : f x = 0)
    (h₁ : HasFDerivAt f (0 : E →L[ℝ] F) x) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y, ‖y-x‖ ≤ R → ‖f y‖ ≤ C * ‖y-x‖^2 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc := hd.continuous_fderiv (by simp)
  obtain ⟨B,hb⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) hc.continuousOn
  let C := max 1 B
  have hp : 1 ≤ C := le_max_left _ _
  refine ⟨C,hp,fun y hy => ?_⟩
  have hn : 0 ≤ R := (norm_nonneg _).trans hy
  have h (z : E) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
      ‖fderiv ℝ f z‖ ≤ C * ‖y-x‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    have hs := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
      (fun a _ => hd.differentiable (by simp) a) hb (Metric.mem_closedBall_self hn)
      (show z ∈ Metric.closedBall x R by rw [Metric.mem_closedBall,dist_eq_norm]; exact hz.trans hy)
    rw [h₁.fderiv,sub_zero] at hs
    exact hs.trans (mul_le_mul (le_max_right _ _) hz (norm_nonneg _) (zero_le_one.trans hp))
  have he := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by norm_num) z) h
    (Metric.mem_closedBall_self (norm_nonneg _)) (show y ∈ Metric.closedBall x ‖y-x‖ by
      rw [Metric.mem_closedBall,dist_eq_norm])
  rwa [h₀,sub_zero,mul_assoc,← sq] at he

theorem gap_le (q : SU2) : gap q ≤ 2 := by
  exact (norm_sub_le (q:Q) 1).trans (by rw [unit_norm,norm_one]; norm_num)

theorem remainder_exists :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : SU2, ‖logQ p - ((p:Q)-1)‖ ≤ C * gap p ^ 2 := by
  let f : Q → Q := fun q => logQ q - (q-1)
  have hf : ContDiff ℝ 2 f := (logQ_smooth 2).sub (contDiff_id.sub contDiff_const)
  have hd : HasFDerivAt f (0 : Q →L[ℝ] Q) 1 := by
    have h := logQ_deriv.sub ((hasFDerivAt_id (𝕜 := ℝ) (1:Q)).sub_const 1)
    exact h.congr_fderiv (sub_self (1 : Q →L[ℝ] Q))
  obtain ⟨C,hC,h⟩ := quadratic_remainder hf (by simp [f]) hd 2
  exact ⟨C,hC,fun p => h _ (gap_le p)⟩

def logCost := remainder_exists.choose

theorem logCost_ge : 1 ≤ logCost := remainder_exists.choose_spec.1

theorem logCost_pos : 0 < logCost := zero_lt_one.trans_le logCost_ge

theorem log_error (p : SU2) : ‖logQ p - ((p:Q)-1)‖ ≤ logCost * gap p ^ 2 :=
  remainder_exists.choose_spec.2 p

theorem gap_log (p : SU2) (h : logCost * gap p ≤ 1/2) :
    gap p ≤ 2 * ‖logQ p‖ := by
  have hh := (abs_le.mp ((abs_norm_sub_norm_le (logQ p) ((p:Q)-1)).trans (log_error p))).1
  change _ ≤ _ - gap p at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h (gap_nonneg p)]

end KS.Axial
