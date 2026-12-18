import KSRefinement.AliasTail

/-!
# A product majorant for continued tent symbols
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent

variable {N : ℕ} {θ : Momentum}

def bump (θ : Momentum) (m : Alias N) := 1 + √(lambda θ m)
def envelope (θ : Momentum) (m : Alias N) := ∏ i, (1 + ‖q θ m i‖)
def decay (θ : Momentum) (m : Alias N) := (envelope θ m ^ 2)⁻¹

theorem lambda_nonneg (θ : Momentum) (m : Alias N) : 0 ≤ lambda θ m := lap_nonneg _ _

theorem bump_one (θ : Momentum) (m : Alias N) : 1 ≤ bump θ m :=
  le_add_of_nonneg_right (sqrt_nonneg _)

theorem bump_pos (θ : Momentum) (m : Alias N) : 0 < bump θ m :=
  zero_lt_one.trans_le (bump_one _ _)

theorem envelope_one (θ : Momentum) (m : Alias N) : 1 ≤ envelope θ m :=
by
  unfold envelope
  rw [Fin.prod_univ_three]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_right (norm_nonneg _))

theorem decay_pos (θ : Momentum) (m : Alias N) : 0 < decay θ m :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans_le (envelope_one _ _)) _)

theorem decay_le (θ : Momentum) (m : Alias N) : decay θ m ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (envelope_one _ _))

theorem axis_le (θ : Momentum) (m : Alias N) (i : Dir) : ‖q θ m i‖ ≤ √(lambda θ m) :=
  Real.le_sqrt_of_sq_le (single_le_sum (f := fun j => ‖q θ m j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

theorem bump_sq (θ : Momentum) (m : Alias N) :
    bump θ m ^ 2 ≤ 2 * (1 + lambda θ m) := by
  unfold bump
  nlinarith only [sq_nonneg (1 - √(lambda θ m)),Real.sq_sqrt (lambda_nonneg θ m)]

theorem bump_le (θ : Momentum) (m : Alias N) : bump θ m ≤ envelope θ m := by
  have hs : √(lambda θ m) ≤ ∑ i, ‖q θ m i‖ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
    change (∑ i : Fin 3, ‖q θ m i‖^2) ≤ _
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    nlinarith [norm_nonneg (q θ m 0),norm_nonneg (q θ m 1),norm_nonneg (q θ m 2)]
  refine (add_le_add_right hs (1:ℝ)).trans ?_
  unfold envelope
  rw [Fin.sum_univ_three,Fin.prod_univ_three]
  have h := norm_nonneg (q θ m 0)
  have h' := norm_nonneg (q θ m 1)
  have h'' := norm_nonneg (q θ m 2)
  nlinarith only [mul_nonneg h h',mul_nonneg h h'',mul_nonneg h' h'',
    mul_nonneg (mul_nonneg h h') h'']

theorem bump_decay (θ : Momentum) (m : Alias N) :
    bump θ m ^ 2 * decay θ m ≤ 1 := by
  have h := zero_lt_one.trans_le (envelope_one θ m)
  rw [decay,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact pow_le_pow_left₀ (bump_pos _ _).le (bump_le _ _) _

theorem bump_decay_sq (θ : Momentum) (m : Alias N) :
    (bump θ m * decay θ m)^2 ≤ decay θ m := by
  rw [mul_pow,sq (decay _ _),← mul_assoc]
  exact mul_le_of_le_one_left (decay_pos _ _).le (bump_decay _ _)

theorem half_decay (θ : Momentum) (m : Alias N) :
    √(bump θ m) * decay θ m ≤ (envelope θ m ^ (3/2:ℝ))⁻¹ := by
  have he := zero_lt_one.trans_le (envelope_one θ m)
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (bump_le θ m)) (decay_pos _ _).le).trans_eq ?_
  rw [decay,sqrt_eq_rpow]
  rw [← Real.rpow_natCast,← Real.rpow_neg he.le,← Real.rpow_neg he.le,← Real.rpow_add he]
  norm_num

theorem sum_half (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) :
    ∑ m : Alias N, √(bump θ m) * decay θ m ≤ aliasCost^3 := by
  let f := fun i (j : Fin N) => ((1+‖wave (θ i) j‖)^(3/2:ℝ))⁻¹
  have he (m : Alias N) : (envelope θ m ^ (3/2:ℝ))⁻¹ = ∏ i, f i (m i) := by
    unfold envelope
    rw [← Real.finsetProd_rpow _ _ (fun _ _ => by positivity),← prod_inv_distrib]
    rfl
  refine (sum_le_sum fun m _ => (half_decay θ m).trans_eq (he m)).trans ?_
  rw [← Fintype.prod_sum f]
  have h := prod_le_prod₀ (s := univ) (f := fun i => ∑ j, f i j) (g := fun _ => aliasCost)
    (fun i _ => sum_nonneg (fun j _ => by unfold f; positivity)) (fun i _ => wave_tail hN (hθ i))
  simpa only [prod_const,card_univ,Dir,Fintype.card_fin] using h

theorem sum_decay (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) :
    ∑ m : Alias N, decay θ m ≤ aliasCost^3 := by
  refine (sum_le_sum ?_).trans (sum_half hN hθ)
  intro m _
  exact le_mul_of_one_le_left (decay_pos _ _).le
    (Real.one_le_sqrt.mpr (bump_one θ m))

end KS.Fiber
