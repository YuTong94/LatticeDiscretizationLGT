import KSRefinement.MatchedInterpolation

/-!
# Comparing finite sums with a bijection of interior indices

These estimates only require a centering map and a uniform exponential
sum. They apply to the shell coordinates, to old roots and to trace terms.
-/
noncomputable section
namespace KS.Shell
open Finset Real
open scoped Classical

variable {I J Z W : Type} [Fintype I] [Fintype J] [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {q : J → W} {z : Z} {y : W} {R θ G A D : ℝ}
  {f : I → ℝ} {g : J → ℝ}

def interiorSum (p : I → Z) (z : Z) (r : ℝ) (f : I → ℝ) :=
  ∑ i : LocalIndex p z r, f i.val

theorem interior_eq (p : I → Z) (z : Z) (r : ℝ) (f : I → ℝ) :
    interiorSum p z r f = ∑ i, if dist z (p i) ≤ r then f i else 0 := by
  rw [← sum_filter]
  symm
  exact sum_subtype _ (fun i => by simp) f

theorem far_estimate (hθ : 0 ≤ θ) (hd : 0 ≤ D) (hg : GrowthAt p θ G) {x : Z}
    (hx : dist z x ≤ R)
    (hf : ∀ i, |f i| ≤ D * exp (-(2*θ) * dist x (p i))) :
    |∑ i, f i - interiorSum p z (2*R) f| ≤ D * G * exp (-θ*R) := by
  rw [interior_eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg x) hd)
    (exp_pos _).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  split
  · rw [sub_self,abs_zero]
    positivity
  next hi =>
    rw [sub_zero,mul_assoc,← exp_add]
    have ht : R ≤ dist x (p i) := by linarith [dist_triangle z x (p i)]
    exact (hf i).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left ht hθ])) hd)

theorem interior_compare (hθ : 0 ≤ θ) (ha : 0 ≤ A) (hg : GrowthAt p θ G)
    (e : LocalIndex p z (2*R) ≃ LocalIndex q y (2*R))
    (he : ∀ i, |f i.val - g (e i).val| ≤ A * exp (-(3*θ)*R)) :
    |interiorSum p z (2*R) f - interiorSum q y (2*R) g| ≤ A * G * exp (-θ*R) := by
  unfold interiorSum
  rw [← e.sum_comp (fun i => g i.val),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => he i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_near hg hθ z (2*R)) (by positivity :
    0 ≤ A * exp (-(3*θ)*R))).trans_eq ?_
  rw [mul_mul_mul_comm,← exp_add,show θ*(2*R) + -(3*θ)*R = -θ*R by ring,mul_comm G]

theorem box_compare (hθ : 0 ≤ θ) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hg : GrowthAt p θ G) (hg' : GrowthAt q θ G)
    {x : Z} {x' : W} (hx : dist z x ≤ R) (hx' : dist y x' ≤ R)
    (hf : ∀ i, |f i| ≤ D * exp (-(2*θ) * dist x (p i)))
    (hf' : ∀ j, |g j| ≤ D * exp (-(2*θ) * dist x' (q j)))
    (e : LocalIndex p z (2*R) ≃ LocalIndex q y (2*R))
    (he : ∀ i, |f i.val - g (e i).val| ≤ A * exp (-(3*θ)*R)) :
    |∑ i, f i - ∑ j, g j| ≤ (D * G + A * G + D * G) * exp (-θ * R) := by
  have hl := far_estimate hθ hd hg hx hf
  have hr := far_estimate hθ hd hg' hx' hf'
  have hm := interior_compare hθ ha hg e he
  rw [abs_sub_comm] at hr
  rw [add_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add hl hm)) hr)

end KS.Shell
