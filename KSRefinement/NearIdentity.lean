import KSRefinement.LogPencil

/-!
# Inversion near the identity

An exponentially weighted row bound below one for the deviation from the
identity gives invertibility even for nonsymmetric matrices. Maximizing a
weighted row of the inverse preserves the full exponent.
-/

noncomputable section
namespace KS.Decay
open Matrix Finset Real

variable {X : Type} [Fintype X] [PseudoMetricSpace X] {η q p : ℝ} {H B : Matrix X X ℝ}

theorem Rows.add (h : Rows η q H) (k : Rows η p B) : Rows η (q+p) (H+B) := by
  intro i
  refine le_trans ?_ (add_le_add (h i) (k i))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add, Matrix.add_apply]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (exp_pos _).le

variable [DecidableEq X]

theorem Rows.nearIdentity_injective (h : Rows η q (1-H)) (hη : 0 ≤ η) (hq : q < 1) :
    Function.Injective H.mulVec := by
  intro v w he
  let x := v - w
  have hx : (1-H) *ᵥ x = x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, show H *ᵥ x = 0 by
      unfold x
      rw [Matrix.mulVec_sub, he, sub_self], sub_zero]
  apply sub_eq_zero.mp
  change x = 0
  by_contra hn
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ (fun j => |x j|) ⟨k, mem_univ _⟩
  have hp : 0 < |x i| := (abs_pos.mpr hk).trans_le (hi k (mem_univ _))
  have hu : ∑ j, |(1-H) i j| ≤ q := by simpa using (h.restrict hη) i
  apply (lt_irrefl |x i|)
  calc
    |x i| = |∑ j, (1-H) i j * x j| := congrArg (fun y => |y i|) hx.symm
    _ ≤ ∑ j, |(1-H) i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |(1-H) i j|) * |x i| := by
        rw [sum_mul]
        refine sum_le_sum fun j hj => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hi j hj) (abs_nonneg _)
    _ ≤ q * |x i| := mul_le_mul_of_nonneg_right hu hp.le
    _ < |x i| := mul_lt_of_lt_one_left hp hq

/-- The factor is independent of dimension and uses the original exponent. -/
theorem Rows.nearIdentity (h : Rows η q (1-H)) (hη : 0 ≤ η) (hq : q < 1) :
    H * H⁻¹ = 1 ∧ H⁻¹ * H = 1 ∧ Rows η (1/(1-q)) H⁻¹ := by
  have hu := Matrix.mulVec_injective_iff_isUnit.mp (h.nearIdentity_injective hη hq)
  have hd := H.isUnit_iff_isUnit_det.mp hu
  have hi := H.mul_nonsing_inv hd
  refine ⟨hi, H.nonsing_inv_mul hd, ?_⟩
  intro i
  let R (k : X) := ∑ j, exp (η * dist k j) * |H⁻¹ k j|
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image univ R ⟨i, mem_univ _⟩
  have hm : Rows η (R k) H⁻¹ := fun j => hk j (mem_univ _)
  have hq₀ : 0 ≤ q := (sum_nonneg fun j _ =>
    mul_nonneg (exp_pos _).le (abs_nonneg _)).trans (h i)
  have hr : 0 ≤ R k := sum_nonneg fun j _ => mul_nonneg (exp_pos _).le (abs_nonneg _)
  have hb := rows_one.add (h.product hm hη hq₀ hr)
  rw [Matrix.sub_mul, Matrix.one_mul, hi, add_sub_cancel] at hb
  refine (hm i).trans ((le_div_iff₀ (sub_pos.mpr hq)).mpr ?_)
  have hk' : R k ≤ 1 + q * R k := hb k
  linarith

end KS.Decay
