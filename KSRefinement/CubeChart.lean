import KSRefinement.GroupCoordinates

/-!
# The actual tree-fixed coordinates and nonlinear constraint

At sufficiently small curvature all retained fine configurations
belong to one logarithm chart around their own coarse reference.
The hard constraint is exact in that chart.
-/
noncomputable section
namespace KS.Cube
open Cover Axial

abbrev Coordinates := Edge → Color

def coords (s : ℕ) (U B : Links) : Coordinates := fun e => angle (displacement s U B e)

def realize (s : ℕ) (B : Links) (Z : Coordinates) : Links :=
  fun e => rotate (Z e) * reference s B e

def constraint (k : ℕ) (B : Links) (Z : Coordinates) : Coordinates :=
  fun e => angle (Binary.raw^[k] (realize (2^k) B Z) e * (B e)⁻¹)

theorem coords_tree {s : ℕ} (hs : 0 < s) {x : Site} {i : Fin 3}
    (U B : Links) (hi : ¬ crosses s x i) (ht : onTree (offset s x,i)) :
    coords s U B (x,i) = 0 := by
  rw [coords,displacement,fixed_tree hs _ hi ht,ref_inside _ _ hi,inv_one,mul_one,angle_one]

theorem realize_zero (s : ℕ) (B : Links) : realize s B 0 = reference s B := by
  funext e
  simp [realize]

theorem constraint_iff {B : Links} {k : ℕ} {Z : Coordinates}
    (hs : ∀ e, gap (Binary.raw^[k] (realize (2^k) B Z) e * (B e)⁻¹) < Chart.width/4) :
    constraint k B Z = 0 ↔ Binary.raw^[k] (realize (2^k) B Z) = B := by
  constructor
  · intro h
    funext e
    have he := congrArg rotate (congrFun h e)
    rw [constraint,rotate_angle (hs e),Pi.zero_apply,rotate_zero] at he
    exact mul_inv_eq_one.mp he
  intro h
  funext e
  rw [constraint,h,mul_inv_cancel,angle_one]
  rfl

theorem forcing_bound {δ : ℝ} {B : Links} (k : ℕ) (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (e : Edge) : ‖constraint k B 0 e‖ ≤ coordCost * forcing k * δ := by
  rw [constraint,realize_zero,mul_assoc]
  exact (angle_le _).trans (mul_le_mul_of_nonneg_left (ref_error k hb hd e) coordCost_nonneg)

theorem coords_bound {δ : ℝ} {U : Links} (k : ℕ) (hu : Axial.Regular δ U) (hd : 0 ≤ δ)
    (e : Edge) :
    ‖coords (2^k) U (Binary.raw^[k] U) e‖ ≤ coordCost * deviationCost k * δ := by
  rw [mul_assoc]
  exact (angle_le (deviation k U e)).trans (mul_le_mul_of_nonneg_left
    (deviation_bound k e hd (fun _ _ => hu _)) coordCost_nonneg)

theorem coords_realize {δ : ℝ} {U : Links} (k : ℕ) (hu : Axial.Regular δ U) (hd : 0 ≤ δ)
    (hc : deviationCost k * δ < Chart.width/4) :
    realize (2^k) (Binary.raw^[k] U) (coords (2^k) U (Binary.raw^[k] U)) = fixed (2^k) U := by
  funext e
  have hs := (deviation_bound (U := U) k e hd (fun _ _ => hu _)).trans_lt hc
  unfold deviation at hs
  rw [realize,coords,rotate_angle hs,displacement]
  group

theorem coords_solution {δ : ℝ} {U : Links} (k : ℕ) (hu : Axial.Regular δ U) (hd : 0 ≤ δ)
    (hc : deviationCost k * δ < Chart.width/4) :
    constraint k (Binary.raw^[k] U) (coords (2^k) U (Binary.raw^[k] U)) = 0 := by
  funext e
  rw [constraint,coords_realize k hu hd hc,fixed_raw,mul_inv_cancel,angle_one]
  rfl

theorem unique_realization :
    ∃ r : ℝ, 0 < r ∧ ∀ (s : ℕ) (U B : Links) (Z : Coordinates), (∀ e, ‖Z e‖ < r) →
      realize s B Z = fixed s U → Z = coords s U B := by
  obtain ⟨r,hr,h⟩ := angle_rotate
  refine ⟨r,hr,fun s U B Z hz he => ?_⟩
  funext e
  rw [coords,displacement,← he,realize,mul_inv_cancel_right,h _ (hz e)]

end KS.Cube
