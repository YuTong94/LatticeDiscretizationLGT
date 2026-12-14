import KSRefinement.QuaternionJet
import KSRefinement.WordRemainder
import KSRefinement.PlaquetteCost

/-!
# Quadratic cost of normalization in quaternion coordinates

The weighted sum loses length only to second order in the chord
radius. The estimate also covers the singular fallback in the total
block map.
-/
noncomputable section
namespace KS.Block
open Wilson Axial Finset
open scoped RealInnerProductSpace

variable {v : Words} {L : ℝ}

theorem total_norm (v : Words) : ‖total v‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_smul,norm_unit,mul_one,Real.norm_eq_abs,abs_of_pos (weight_pos _)]
    using weight_sum.le

theorem radial_cost (h : ∀ b, gap (v b) ≤ L) :
    ‖(raw v : Q) - total v‖ ≤ L^2/2 := by
  have hr (b : Offset) : 1-L^2/2 ≤ ⟪(v b : Q), (1:Q)⟫ := by
    have hg := pow_le_pow_left₀ (gap_nonneg _) (h b) 2
    rw [gap,norm_sub_sq_real,norm_unit,norm_one] at hg
    linarith only [hg]
  have ht : 1-L^2/2 ≤ ‖total v‖ := by
    refine le_trans (b := ⟪total v,(1:Q)⟫) ?_ (by
      simpa using real_inner_le_norm (total v) (1:Q))
    rw [total,sum_inner]
    simp only [real_inner_smul_left]
    exact le_trans (le_of_eq (by rw [← sum_mul,weight_sum,one_mul]))
      (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hr b) (weight_pos b).le)
  have hu : total v = ‖total v‖ • (raw v : Q) := by
    by_cases he : total v = 0
    · simp [he]
    rw [raw,normalize_val _ he,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr he),one_smul]
  have he : (raw v : Q) - total v = (1-‖total v‖) • (raw v : Q) := by
    rw [sub_smul,one_smul,← hu]
  rw [he,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (total_norm v)),norm_unit,mul_one]
  linarith only [ht]

def meanCoord (f : Offset → ℝ) := ∑ b, weight b * f b

theorem coord_total (v : Words) (i : Fin 3) :
    tangentCoord i (total v) = meanCoord (fun b => tangentCoord i (v b)) := by
  simp only [total,meanCoord,tangentCoord,inner_sum,real_inner_smul_right,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem mean_le {f g : Offset → ℝ} (h : ∀ b, |f b - g b| ≤ L) :
    |meanCoord f - meanCoord g| ≤ L := by
  rw [meanCoord,meanCoord,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun b => weight b * L) ?_).trans_eq ?_)
  · intro b _
    rw [← mul_sub,abs_mul,abs_of_pos (weight_pos _)]
    exact mul_le_mul_of_nonneg_left (h b) (weight_pos b).le
  rw [← sum_mul,weight_sum,one_mul]

theorem linear_average {i : Fin 3} {a : Offset → ℝ}
    (h : ∀ b, LinearWord i (v b) (a b) L) :
    LinearWord i (raw v) (meanCoord a) (2*L) := by
  have hg := fun b => (h b).length
  refine ⟨raw_gap hg, (abs_sub_le _ (tangentCoord i (total v)) _).trans ?_⟩
  have h₁ := (tangent_le i ((raw v : Q)-total v)).trans
    (mul_le_mul_of_nonneg_left (radial_cost hg) zero_le_two)
  rw [tangent_sub] at h₁
  have h₂ : |tangentCoord i (total v) - meanCoord a| ≤ 2 * Axial.logCost * L^2 := by
    rw [coord_total]
    exact mean_le fun b => (h b).remainder
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right logCost_ge (sq_nonneg L),sq_nonneg L]

end KS.Block
