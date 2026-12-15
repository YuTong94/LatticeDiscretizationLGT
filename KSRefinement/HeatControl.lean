import KSRefinement.HeatUniform

/-!
# Deterministic bounds for the spatial heat evolution

This treats bounded terminal data and the residual band. The
argument works uniformly at time zero as well as positive times.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

variable {f g : SpatialHeat.Field N} {α β A B : ℝ} {l d : List (Vertex N)}

theorem Control.mono (h : Control f α A) (he : A ≤ B) : Control f α B :=
  fun _ hl hn _ hu => (h _ hl hn _ hu).trans he

theorem Control.add (hf : Control f α A) (hg : Control g α B) :
    Control (f+g) α (A+B) := by
  intro l hl hn u hu
  rw [map_add]
  have ht := mul_le_mul_of_nonneg_left (norm_add_le (evolve l u f) (evolve l u g))
    (Real.rpow_nonneg (length_pos N hu.1).le (α+l.length))
  rw [mul_add] at ht
  exact ht.trans (add_le_add (hf l hl hn u hu) (hg l hl hn u hu))

theorem Control.cost (hf : Control f α A) : 0 ≤ A :=
  le_trans (mul_nonneg (Real.rpow_nonneg (length_pos N le_rfl).le _) (norm_nonneg _))
    (hf.value ⟨le_rfl,zero_le_one⟩)

theorem small_weight (hα : 0 ≤ α) (hα' : α ≤ 1) (hu : u ∈ Set.Icc (0:ℝ) 1) (N : ℕ)
    [NeZero N] : length N u ^ α ≤ 2 := by
  refine (Real.rpow_le_rpow (length_pos N hu.1).le (length_le_two N hu.1 hu.2) hα).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hα').trans_eq
    (Real.rpow_one _)

theorem control_bounded (hα : 0 ≤ α) (hα' : α ≤ 1) (hf : ‖f‖ ≤ A) :
    Control f α (6*A) := by
  intro l hl hn u hu
  have hp := length_pos N hu.1
  have he : length N u ^ l.length * ‖evolve l u‖ ≤ 3 := by
    rcases l with _|⟨a,_|⟨b,l⟩⟩
    · rw [evolve_nil,List.length_nil,pow_zero,one_mul]
      exact (heat_contract N hu.1).trans (by norm_num)
    · rw [evolve_cons,evolve_nil,show [a].length = 1 by rfl,pow_one]
      exact (hl a (by simp)).gradient_est hu.1
    simp at hn
  rw [Real.rpow_add hp,Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left ((evolve l u).le_opNorm _) (by positivity)).trans ?_
  rw [← mul_assoc,mul_assoc _ _ ‖evolve l u‖,show (6:ℝ)=2*3 by norm_num]
  exact mul_le_mul (mul_le_mul (small_weight hα hα' hu N) he (by positivity)
    (by norm_num)) hf (norm_nonneg _) (by norm_num)

theorem Control.word_product (hf : Control f α A) (hg : Control g β B)
    (hl : Steps l) (hd : Steps d) (he : l.length + d.length = 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : 0 ≤ v) :
    length N u ^ (α+β+1) * ‖heat N v (evolve l u f * evolve d u g)‖ ≤ A*B := by
  have hp := length_pos N hu.1
  have hn : (l.length:ℝ)+d.length = 1 := by exact_mod_cast he
  have hs : ‖heat N v (evolve l u f * evolve d u g)‖ ≤
      ‖evolve l u f‖ * ‖evolve d u g‖ :=
    ((heat N v).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (heat_contract N hv)).trans (norm_mul_le ..))
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [show α+β+1 = (α+l.length)+(β+d.length) by linarith,Real.rpow_add hp,mul_mul_mul_comm]
  exact mul_le_mul (hf l hl (by omega) _ hu) (hg d hd (by omega) _ hu)
    (by positivity) hf.cost

end KS.SpatialHeat
