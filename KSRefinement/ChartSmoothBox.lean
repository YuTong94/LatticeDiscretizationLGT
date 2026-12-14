import KSRefinement.SmoothConstraint

/-!
# A smooth product box uniform in the periods and the coarse connection

A four-link perturbation costs at most four times the largest link
perturbation in chord distance. Arbitrary holonomies are allowed.
-/
noncomputable section
namespace KS
open Axial Cover
open Wilson (SU2)

theorem Axial.ratio_mul (a b c d : SU2) :
    gap ((a*b)*(c*d)⁻¹) ≤ gap (a*c⁻¹) + gap (b*d⁻¹) := by
  rw [show (a*b)*(c*d)⁻¹ = (a*c⁻¹)*(c*(b*d⁻¹)*c⁻¹) by group]
  exact (gap_mul _ _).trans_eq (by rw [gap_conj])

theorem Axial.ratio_inv (a b : SU2) : gap (a⁻¹*(b⁻¹)⁻¹) = gap (a*b⁻¹) := by
  rw [show a⁻¹*(b⁻¹)⁻¹ = a⁻¹*(a*b⁻¹)⁻¹*(a⁻¹)⁻¹ by group,gap_conj,gap_inv]

theorem Axial.face_ratio {A : ℝ} {U V : Links} (h : ∀ e, gap (U e * (V e)⁻¹) ≤ A)
    (v : Site) (i j : Fin 3) :
    gap (face U v i j * (face V v i j)⁻¹) ≤ 4*A := by
  have hi (e : Edge) : gap ((U e)⁻¹*((V e)⁻¹)⁻¹) ≤ A := (ratio_inv ..).trans_le (h e)
  unfold face
  exact (ratio_mul ..).trans ((add_le_add ((ratio_mul ..).trans (add_le_add
    ((ratio_mul ..).trans (add_le_add (h _) (h _))) (hi _))) (hi _)).trans_eq (by ring))

theorem Axial.perturb {A δ : ℝ} {U V : Links} (hv : Axial.Regular δ V)
    (h : ∀ e, gap (U e * (V e)⁻¹) ≤ A) : Axial.Regular (4*A+δ) U := by
  intro v i j
  have he := (le_abs_self _).trans ((gap_diff _ _).trans (face_ratio h v i j))
  exact sub_le_iff_le_add.mp (he.trans_eq rfl) |>.trans (add_le_add le_rfl (hv _ _ _))

theorem Cube.realize_regular {s : ℕ} {δ r : ℝ} {B : Links} {Z : Cube.Coordinates}
    (hs : 0 < s) (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hz : ∀ e, ‖Z e‖ ≤ r) : Axial.Regular (12*r+δ) (Cube.realize s B Z) := by
  rw [show 12*r = 4*(3*r) by ring]
  refine perturb (Cube.ref_regular hs hb hd) fun e => ?_
  rw [Cube.realize,mul_inv_cancel_right]
  exact (Cube.rotate_gap _).trans (mul_le_mul_of_nonneg_left (hz _) (by norm_num))

namespace Flat
open scoped Classical

variable {N T k : ℕ} [NeZero N] [NeZero T]

theorem array_bound (x : Source N T k → ℝ) (e : Edge) : ‖array x e‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  simp only [array,Cube.inflate]
  split
  · rw [Pi.zero_apply,norm_zero]
    exact norm_nonneg _
  exact norm_le_pi_norm x _

theorem background_regular {δ r : ℝ} {B : Links} {x : Source N T k → ℝ}
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ) (hx : ‖x‖ ≤ r) :
    Axial.Regular (12*r+δ) (background N T k B x) :=
  Cube.realize_regular (by positivity) hb hd fun e => (array_bound x e).trans hx

theorem smooth_box (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ N T : ℕ, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular r B →
      ∀ x : Source N T k → ℝ, ‖x‖ ≤ r → ∀ n : ℕ, ContDiffAt ℝ n (hard N T k B) x := by
  let r := 1/(2*48*(640:ℝ)^k*13)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  intro N T _ _ B hb x hx n
  apply hard_smooth n (background_regular hb hr.le hx) (by positivity)
  have he : 48 * (640^k * (12*r+r)) = (1:ℝ)/2 := by
    unfold r
    field_simp
    ring
  rw [he]
  norm_num

end Flat
end KS
