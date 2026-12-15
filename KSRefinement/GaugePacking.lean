import KSRefinement.AxialCurvature
import KSRefinement.Gauge

/-!
# A separated family in the three-sphere

Use the upper hemisphere over a cube of imaginary quaternions. Distances
between any two samples dominate the separation of any one coordinate.
-/
noncomputable section
namespace KS.Gauge
open Wilson Cover Axial
open scoped Classical NNReal
variable {m K : ℕ} {a b x y z w : Site} {s A B δ : ℝ}

theorem dist_unit (a b : SU2) : dist a b = ‖(a : Q)-b‖ := by
  rw [Subtype.dist_eq,dist_eq_norm]

theorem dist_gap (a b : SU2) : dist a b = gap (a*b⁻¹) := by
  rw [dist_unit,gap_ratio]

theorem dist_two (a b : SU2) : dist a b ≤ 2 := by
  rw [dist_unit]
  simpa [unit_norm] using (norm_sub_le (a:Q) (b:Q)).trans
    (show ‖(a:Q)‖ + ‖(b:Q)‖ ≤ 2 by rw [unit_norm,unit_norm]; norm_num)

theorem invariant : BiInvariant SU2 := by
  constructor
  · intro a b c
    rw [dist_unit,dist_unit,Submonoid.coe_mul,Submonoid.coe_mul,← mul_sub,norm_mul,unit_norm,one_mul]
  · intro a b c
    rw [dist_unit,dist_unit,Submonoid.coe_mul,Submonoid.coe_mul,← sub_mul,norm_mul,unit_norm,mul_one]

def unitElement {v : Q} (h : ‖v‖ = 1) : SU2 :=
  ⟨v,by
    rw [unitary.mem_iff,Quaternion.star_mul_self,Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self,h,one_mul,Quaternion.coe_one]
    exact ⟨rfl,rfl⟩⟩

def tick (i : Fin m) : ℝ := i.val / (2*(m:ℝ))

private theorem tick_small (i : Fin m) : tick i ^ 2 ≤ 1 / 4 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have h : tick i ≤ 1 / 2 := by
    rw [tick,div_le_iff₀ (by positivity)]
    linarith [show (i.val:ℝ) < m by exact_mod_cast i.isLt]
  have h' : 0 ≤ tick i := by unfold tick; positivity
  nlinarith

private theorem tick_dist (i j : Fin m) (h : i ≠ j) :
    4 * (1 / (8*(m:ℝ))) ≤ |tick i - tick j| := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have h' : 1 ≤ |(i.val:ℝ)-j.val| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt|hlt
    · have hh : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hlt
      exact le_trans (by linarith : 1 ≤ -((i.val:ℝ)-j.val)) (neg_le_abs _)
    · have hh : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast hlt
      exact le_trans (by linarith : 1 ≤ (i.val:ℝ)-j.val) (le_abs_self _)
  rw [tick,tick,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*(m:ℝ))]
  apply le_trans _ (div_le_div_of_nonneg_right h' (by positivity : 0 ≤ 2*(m:ℝ)))
  exact le_of_eq (by field_simp; ring)

abbrev Sample (m : ℕ) := Fin 3 → Fin m

def sample (i : Sample m) : Q :=
  ⟨Real.sqrt (1 - tick (i 0)^2 - tick (i 1)^2 - tick (i 2)^2),
    tick (i 0),tick (i 1),tick (i 2)⟩

theorem sample_unit (i : Sample m) : ‖sample i‖ = 1 := by
  have h : 0 ≤ 1 - tick (i 0)^2 - tick (i 1)^2 - tick (i 2)^2 := by
    linarith [tick_small (i 0),tick_small (i 1),tick_small (i 2)]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  simp only [sample,Real.sq_sqrt h]
  ring

theorem sample_separated (i j : Sample m) (h : i ≠ j) :
    4 * (1 / (8*(m:ℝ))) ≤ dist (sample i) (sample j) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  refine (tick_dist _ _ hk).trans ?_
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,pow_two ‖_‖,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def',
    Quaternion.sub_imI,Quaternion.sub_imJ,Quaternion.sub_imK]
  fin_cases k <;> simp only [Fin.zero_eta,Fin.isValue,sample] <;>
    linarith! [sq_nonneg (tick (i 0)-tick (j 0)), sq_nonneg (tick (i 1)-tick (j 1)),
      sq_nonneg (tick (i 2)-tick (j 2)),sq_nonneg (sample i-sample j).re]

end KS.Gauge
