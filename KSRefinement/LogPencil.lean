import KSRefinement.InverseConsequences

/-!
# Resolvents on the line from the identity to the Hessian

The logarithm integrand is a product with the inverse of the pencil
(1-t) I + t H. This form performs the necessary cancellation before
any absolute values are taken.
-/
noncomputable section
namespace KS.Decay
open Matrix Finset Real
variable {X : Type} [Fintype X] [DecidableEq X]
  {H R U : Matrix X X ℝ} {g V η C t : ℝ}

section
variable [PseudoMetricSpace X]

theorem rows_one : Rows η 1 (1 : Matrix X X ℝ) := by
  intro i
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.one_apply, hji.symm]
  · simp

omit [DecidableEq X] in
theorem Rows.scale (h : Rows η C H) (ht : 0 ≤ t) : Rows η (t*C) (t • H) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) ht)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, mul_left_comm]

def pencilCost (V g : ℝ) := max 1 (V / min 1 (g/2))

theorem Controlled.pencil (h : Controlled η V g H) (hg : 0 < g) (hV : 0 < V)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hi : ((1-t) • (1 : Matrix X X ℝ) + t • H) * R = 1) :
    Rows η (pencilCost V g) R := by
  rcases ht.1.eq_or_lt with e | ht'
  · subst t
    simp only [sub_zero, one_smul, zero_smul, add_zero, Matrix.one_mul] at hi
    rw [hi]
    exact rows_one.enlarge (le_max_left ..)
  let u := (1-t)/t
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.2) ht'.le
  have he : ((1-t) • (1 : Matrix X X ℝ) + t • H) = t • shift H u := by
    rw [shift, smul_add, smul_smul, mul_div_cancel₀ _ ht'.ne', add_comm]
  rw [he, Matrix.smul_mul, ← Matrix.mul_smul] at hi
  have hr : R = t⁻¹ • (shift H u)⁻¹ := by
    rw [Matrix.inv_eq_right_inv hi, inv_smul_smul₀ ht'.ne']
  rw [hr]
  apply ((h.one_add hg hV hu).scale (inv_nonneg.mpr ht'.le)).enlarge
  have heq : 1+u = t⁻¹ := by
    unfold u
    field_simp
  rw [heq, mul_div_cancel₀ _ (inv_ne_zero ht'.ne')]
  exact le_max_right ..
end

/-- Functional calculus in a fixed real orthonormal eigenbasis. -/
def rep (U : Matrix X X ℝ) (d : X → ℝ) := U * diagonal d * Uᵀ

theorem rep_mul (hu : U * Uᵀ = 1) (d e : X → ℝ) :
    rep U d * rep U e = rep U (fun k => d k * e k) := by
  have h' : Uᵀ * U = 1 := mul_eq_one_comm.mp hu
  unfold rep
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U * diagonal d),
    h', Matrix.mul_one, Matrix.mul_assoc U (diagonal d), Matrix.diagonal_mul_diagonal]

theorem rep_entry (U : Matrix X X ℝ) (d : X → ℝ) (i j : X) :
    rep U d i j = ∑ k, (U i k * U j k) * d k := by
  rw [rep, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

theorem rep_const (hu : U * Uᵀ = 1) (a : ℝ) :
    rep U (fun _ => a) = a • (1 : Matrix X X ℝ) := by
  rw [rep, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hu]

theorem rep_pencil {d : X → ℝ} (hu : U * Uᵀ = 1) (he : H = rep U d)
    (hd : ∀ k, 0 < d k) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((1-t) • (1 : Matrix X X ℝ) + t • H) *
      rep U (fun k => ((1-t) + t*d k)⁻¹) = 1 := by
  have hh : ((1-t) • (1 : Matrix X X ℝ) + t • H) =
      rep U (fun k => (1-t) + t*d k) := by
    rw [he, ← rep_const hu, rep, rep, rep, ← Matrix.diagonal_add, Matrix.mul_add,
      Matrix.add_mul, show (fun k => t * d k) = t • d by rfl, Matrix.diagonal_smul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hh, rep_mul hu]
  have hp (k : X) : 0 < 1-t+t*d k := by
    rcases ht.1.eq_or_lt with e|h
    · simp [← e]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h (hd k))
  rw [show (fun k => (1-t+t*d k)*(1-t+t*d k)⁻¹) = (fun _ => (1:ℝ))
    from funext fun k => mul_inv_cancel₀ (hp k).ne', rep_const hu, one_smul]

theorem rep_difference {d : X → ℝ} (hu : U * Uᵀ = 1) (he : H = rep U d) :
    H-1 = rep U (fun k => d k - 1) := by
  have h₁ := rep_const hu 1
  rw [one_smul] at h₁
  rw [he, ← h₁, rep, rep, rep, ← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

end KS.Decay
