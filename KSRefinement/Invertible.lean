import KSRefinement.DecayBasic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix invertibility from coercivity

We use the actual finite matrix inverse. Positivity forces the nullspace to
vanish, so Mathlib's totalized inverse is a genuine two-sided inverse. The
shift by u increases the lower bound by u in the same coordinates.
-/
noncomputable section
namespace KS.Decay
open Finset
open scoped Matrix

variable {X : Type} [Fintype X] {H : Matrix X X ℝ} {g : ℝ}

theorem quad_as_mulVec (H : Matrix X X ℝ) (v : X → ℝ) :
    quad H v = ∑ i, v i * (H *ᵥ v) i := by
  simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem Gap.injective (h : Gap g H) (hg : 0 < g) :
    Function.Injective H.mulVec := by
  intro v w eq
  have hzero : H *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, eq, sub_self]
  have hq := h (v - w)
  rw [quad_as_mulVec, hzero] at hq
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hq
  have hm : mass (v - w) ≤ 0 := by
    apply le_of_mul_le_mul_left _ hg
    rwa [mul_zero]
  apply sub_eq_zero.mp
  ext i
  have hle : (v - w) i ^ 2 ≤ mass (v - w) :=
    Finset.single_le_sum (f := fun j => ((v - w) j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hle.trans hm) (sq_nonneg _))

variable [DecidableEq X]

theorem Gap.det_unit (h : Gap g H) (hg : 0 < g) : IsUnit H.det :=
  H.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp (h.injective hg))

theorem Gap.mul_inv (h : Gap g H) (hg : 0 < g) : H * H⁻¹ = 1 :=
  H.mul_nonsing_inv (h.det_unit hg)

theorem Gap.inv_mul (h : Gap g H) (hg : 0 < g) : H⁻¹ * H = 1 :=
  H.nonsing_inv_mul (h.det_unit hg)

theorem quad_shift (H : Matrix X X ℝ) (u : ℝ) (v : X → ℝ) :
    quad (shift H u) v = quad H v + u * mass v := by
  rw [quad_as_mulVec, quad_as_mulVec, shift, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec, mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Gap.shifted (h : Gap g H) (u : ℝ) : Gap (g + u) (shift H u) := by
  intro v
  rw [quad_shift, add_mul]
  exact add_le_add (h v) le_rfl

omit [Fintype X] in
theorem shift_symmetric (h : ∀ i j, H i j = H j i) (u : ℝ) :
    ∀ i j, shift H u i j = shift H u j i := by
  intro i j
  simp only [shift, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [h i j]
  simp only [eq_comm (a := i)]

theorem inv_symmetric (h : ∀ i j, H i j = H j i) :
    ∀ i j, H⁻¹ i j = H⁻¹ j i := by
  have ht : Hᵀ = H := Matrix.ext fun i j => h j i
  have hi : H⁻¹ᵀ = H⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
  intro i j
  exact congrArg (fun A : Matrix X X ℝ => A j i) hi

end KS.Decay
