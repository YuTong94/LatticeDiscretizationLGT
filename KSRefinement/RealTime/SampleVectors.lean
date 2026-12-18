import KSRefinement.RealTime.SampleCoefficients
import KSRefinement.RealTime.Endpoints

/-!
# A common approximation of regularized end vectors

Pair the vector error with itself. Weak holomorphy in the strip
suffices, and the coefficients were chosen before either system.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real
open scoped InnerProductSpace
variable {r δ T t u : ℝ} {N : ℕ}

theorem Nodes.vector_coefficients (X : Nodes r δ N) (hr : 0 < r)
    (ht : |t| ≤ T) (hu : 0 < u) (hu' : u ≤ r) (hn : 64 ≤ innerRate r T*N) :
    ∃ c : Fin N → ℂ, (∑ i, ‖c i‖) ≤ exp (41*N) ∧
      ∀ {α : Type} (S : System α) (x : S.H), S.L.Ready (32*r) x →
        ‖S.L.move (u+imaginary t) x - ∑ i, c i • S.L.move (X.point i) x‖ ≤
          6*exp (-(rate r T*N*u)) := by
  let ε := 3*exp (-(rate r T*N*u))
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hz : (↑u+imaginary t) ∈ strip (32*r) := by
    simp only [strip,Set.mem_ofPred,Complex.add_re,Complex.ofReal_re,imaginary_re,add_zero]
    exact ⟨hu,by linarith⟩
  obtain ⟨c,hc,h⟩ := coefficients (exp_pos (38*N)) hε X.point ⟨_,hz⟩
    (fun f M hm ha hb hf => by
      simp_rw [div_eq_mul_inv,← Real.exp_neg] at hf
      exact (X.propagate hr hm ha hb hf ht hu hu' hn).trans_eq (by unfold ε; ring))
  refine ⟨c,hc.trans ?_,?_⟩
  · have hp := rate_pos hr ((abs_nonneg t).trans ht)
    have he : ε ≤ 3 := mul_le_of_le_one_right (by norm_num)
      (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))
    have hN : (N:ℝ)*3 ≤ exp (3*N) := by linarith [add_one_le_exp (3*N)]
    rw [show 41*(N:ℝ) = 3*N+38*N by ring,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg _)).trans hN) (exp_pos _).le
  intro α S x hx
  let y := S.L.move (u+imaginary t) x - ∑ i, c i • S.L.move (X.point i) x
  have he : ‖⟪y,y⟫_ℂ‖ ≤ ε*(‖y‖*2) := by
    have hh := h _ _ (by positivity : 0 ≤ ‖y‖*2) (hx.right y) (fun z hz' =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hx.at_point hz').2 (norm_nonneg _)))
    change ‖⟪y,S.L.move (u+imaginary t) x - ∑ i, c i • S.L.move (X.point i) x⟫_ℂ‖ ≤ _
    rw [inner_sub_right,inner_sum]
    simp only [inner_smul_right]
    exact hh
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at he
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with h₀|h₀
  · rw [← h₀]; positivity
  apply le_of_mul_le_mul_left _ h₀
  exact (sq ‖y‖).symm.le.trans (he.trans_eq (by unfold ε; ring))

end KS.RealTime.Sampling
