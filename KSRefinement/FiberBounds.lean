import KSRefinement.FiberIdentities

/-!
# Euclidean norm estimates in the real Brillouin zone

All constants are uniform over positive integer refinement factors.
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent
variable {N : ℕ} (hN : 0 < N) {θ : Momentum} (hθ : ∀ i, |θ i| ≤ π)

theorem half_chord : (1:ℝ)/2 ≤ 2/π := by
  rw [le_div_iff₀ pi_pos]
  linarith only [pi_le_four]

theorem frequency_pos (ht : 0 < frequency θ) : 0 < freqSq θ := by
  rw [← frequency_sq]
  exact pow_pos ht _

include hθ in
theorem frequency_bound : frequency θ ≤ 128 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, (sum_le_sum (s := univ) (g := fun _ => (4:ℝ)^2)
    fun i _ => ?_).trans ?_⟩
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hθ i).trans pi_le_four) 2
  norm_num [Dir]

include hN in
theorem eval_bound (v : Scalar N) : ‖eval hN v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,eval_apply]
  exact single_le_sum (f := fun m => ‖v m‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)

include hN hθ

theorem contractL (x : Links N) : ‖L N θ x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,links_sq]
  exact link_contraction hN hθ (fun m i => x (m,i))

theorem contractM (v : Scalar N) : ‖M N θ v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  exact vertex_contraction hN hθ v

theorem contractStar (z : ℂ) : ‖Mstar N θ z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  exact adjoint_contraction hN hθ z

theorem high_bound (x : Links N) : ‖x - low hN x‖ ≤ gradNorm θ x := by
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ gradNorm θ x from sqrt_nonneg _)).mp
  rw [links_sq,← sum_erase_add _ _ (mem_univ (origin hN)),gradNorm_sq]
  have hh (m) (hm : m ∈ univ.erase (origin hN)) :
      (∑ i, ‖(x - low hN x) (m,i)‖^2) = ∑ i, ‖x (m,i)‖^2 := by
    simp [show m ≠ origin hN from (mem_erase.mp hm).1]
  rw [sum_congr rfl hh]
  simp only [PiLp.sub_apply,low_apply,ite_true,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    sum_const_zero,add_zero]
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
    (Tent.high_bound hN hθ (fun m i => x (m,i)))

theorem low_bound (x : Links N) : ‖low hN x‖ ≤ 128 * ‖L N θ (low hN x)‖ := by
  have h₁ : ‖low hN x‖^2 = ∑ i, ‖x (origin hN,i)‖^2 := by
    rw [links_sq,sum_eq_single (origin hN)]
    · simp
    · intro m _ hm
      simp [hm]
    simp
  have h₂ (i : Dir) : L N θ (low hN x) i = link N θ i * x (origin hN,i) := by
    simp [mul_ite]
  have hh : (1/2:ℝ)^14 * ‖low hN x‖^2 ≤ ‖L N θ (low hN x)‖^2 := by
    rw [h₁,norm_sq]
    simp only [h₂]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) half_chord 14)
      (sum_nonneg fun _ _ => sq_nonneg _)).trans (link_low_bound hN hθ (fun i => x (origin hN,i)))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  linarith only [hh]

theorem fine_gap (x : Links N) : frequency θ * ‖x‖ ≤ 2 * gradNorm θ x := by
  have hf : 0 ≤ frequency θ := sqrt_nonneg _
  have hg : 0 ≤ gradNorm θ x := sqrt_nonneg _
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,frequency_sq,links_sq,mul_pow,gradNorm_sq,energy,mul_sum,mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) half_chord 2)
    (freqSq_nonneg θ)).trans (lap_lower hN hθ m)
  rw [← mul_assoc ((2:ℝ)^2)]
  exact mul_le_mul_of_nonneg_right (by unfold lambda; linarith only [hh])
    (sum_nonneg fun _ _ => sq_nonneg _)

omit hN in
theorem coarse_gap (z : ℂ) : frequency θ * ‖z‖ ≤ 2 * ‖coarse θ z‖ := by
  have hf : 0 ≤ frequency θ := sqrt_nonneg _
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,frequency_sq,freqSq,sum_mul,mul_pow,norm_sq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [coarse_apply,norm_mul,mul_pow,← mul_assoc]
  have hh := (mul_le_mul_of_nonneg_right half_chord (abs_nonneg _)).trans (chord_lower (hθ i))
  have h₁ := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,sq_abs] at h₁
  exact mul_le_mul_of_nonneg_right (by unfold Q; linarith only [h₁]) (sq_nonneg _)

theorem ratio_bounds (ht : 0 < frequency θ) (m : Alias N) :
    0 < ratio θ m ∧ ratio θ m ≤ 4 := by
  obtain ⟨hp,hh⟩ := scalar_inverse hN hθ (frequency_pos ht) m
  refine ⟨hp,hh.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) half_chord 2]

theorem J_bound (ht : 0 < frequency θ) (v : Scalar N) : ‖J N θ v‖ ≤ 4 * ‖v‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [norm_sq,mul_pow,norm_sq,mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hh := ratio_bounds hN hθ ht m
  rw [J_apply,norm_mul,Complex.norm_of_nonneg hh.1.le,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.1.le hh.2 _) (sq_nonneg _)

end KS.Fiber
