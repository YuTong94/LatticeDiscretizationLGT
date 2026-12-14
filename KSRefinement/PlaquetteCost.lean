import KSRefinement.BlockReflection

/-!
# Exact plaquette cost and chord estimates

The chord is bi-invariant and its square is twice the fundamental
Wilson cost. A normalized average is within twice the maximum chord
of its inputs, including the singular fallback.
-/

noncomputable section
namespace KS.Axial
open Wilson Cover

def cost (p : SU2) := 1 - normalizedTrace p

theorem cost_nonneg (p : SU2) : 0 ≤ cost p :=
  sub_nonneg.mpr ((le_abs_self _).trans (abs_normalizedTrace_le_one _))

theorem cost_le (p : SU2) : cost p ≤ 2 := by
  unfold cost
  linarith [(abs_le.mp (abs_normalizedTrace_le_one p)).1]

@[simp] theorem cost_one : cost 1 = 0 := by
  change 1 - (1:Q).re = 0
  exact sub_self (1:ℝ)

theorem gap_sq (p : SU2) : gap p ^ 2 = 2 * cost p := by
  have h := normSq_eq_one p
  rw [Quaternion.normSq_def'] at h
  rw [gap,sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def',cost,normalizedTrace]
  simp only [Quaternion.sub_re,Quaternion.one_re,Quaternion.sub_imI,Quaternion.one_imI,
    Quaternion.sub_imJ,Quaternion.one_imJ,Quaternion.sub_imK,Quaternion.one_imK]
  linarith only [h]

theorem gap_nonneg (p : SU2) : 0 ≤ gap p := norm_nonneg _

theorem gap_inv (p : SU2) : gap p⁻¹ = gap p := by
  have h := gap_ratio 1 p
  rw [one_mul,norm_sub_rev] at h
  exact h

theorem gap_mul (p q : SU2) : gap (p*q) ≤ gap p + gap q := by
  have h := (abs_le.mp (gap_diff (p*q) q)).2
  rw [mul_inv_cancel_right] at h
  exact sub_le_iff_le_add.mp h

theorem cost_inv (p : SU2) : cost p⁻¹ = cost p := by
  have h := gap_sq p⁻¹
  rw [gap_inv,gap_sq] at h
  linarith only [h]

theorem cost_conj (g p : SU2) : cost (g*p*g⁻¹) = cost p := by
  rw [cost,normalizedTrace_conj,cost]

theorem face_swap (U : Links) (x : Site) (i j : Fin 3) :
    face U x j i = (face U x i j)⁻¹ := by
  unfold face
  group

@[simp] theorem face_same (U : Links) (x : Site) (i : Fin 3) : face U x i i = 1 := by
  unfold face
  group

theorem face_gap (U : Links) (x : Site) (i j : Fin 3) :
    gap (face U x i j) ≤ gap (U (x,i)) + gap (U (step x i,j)) +
      gap (U (step x j,i)) + gap (U (x,j)) := by
  unfold face
  refine (gap_mul _ _).trans (add_le_add ((gap_mul _ _).trans (add_le_add
    (gap_mul _ _) (gap_inv _).le)) (gap_inv _).le)

end KS.Axial
namespace KS.Block
open Axial Wilson Finset

variable {v : Words} {A : ℝ}

theorem total_dist (h : ∀ b, gap (v b) ≤ A) : ‖total v - 1‖ ≤ A := by
  have he : total v - 1 = ∑ b, weight b • ((v b : Q)-1) := by
    simp only [total,smul_sub,sum_sub_distrib,← sum_smul,weight_sum,one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun b => weight b * A) ?_).trans_eq ?_)
  · intro b _
    rw [norm_smul,Real.norm_of_nonneg (weight_pos b).le]
    exact mul_le_mul_of_nonneg_left (h b) (weight_pos b).le
  rw [← sum_mul,weight_sum,one_mul]

theorem total_ne (h : ∀ b, gap (v b) ≤ A) (ha : A < 1) : total v ≠ 0 := by
  intro he
  have hh := (total_dist h).trans_lt ha
  rw [he,zero_sub,norm_neg,norm_one] at hh
  exact lt_irrefl _ hh

theorem raw_gap (h : ∀ b, gap (v b) ≤ A) : gap (raw v) ≤ 2*A := by
  by_cases he : total v = 0
  · rw [raw_singular he]
    linarith only [h center,gap_nonneg (v center)]
  have hu : total v = ‖total v‖ • (raw v : Q) := by
    rw [raw,normalize_val _ he,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr he),one_smul]
  have ht : ‖(raw v : Q) - total v‖ ≤ ‖total v - 1‖ := by
    have hh : (raw v : Q) - total v = (1-‖total v‖) • (raw v : Q) := by
      rw [sub_smul,one_smul,← hu]
    rw [hh,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_sub_comm]
    simpa only [norm_one] using abs_norm_sub_norm_le (total v) (1:Q)
  rw [two_mul]
  have hd := dist_triangle (raw v:Q) (total v) 1
  simp only [dist_eq_norm] at hd
  exact hd.trans
    (add_le_add (ht.trans (total_dist h)) (total_dist h))

end KS.Block
