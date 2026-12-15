import KSRefinement.GaussianMinimum

/-!
# First variation and uniqueness for the periodic quadratic constraint

The multiplier may be computed with any right inverse of the constraint.
This includes the finite stencil, avoiding a loss of locality.
-/
noncomputable section
namespace KS.Decay
open Finset
open scoped Matrix

variable {I J : Type} [Fintype I]
    {L : Matrix J I ℝ} {H : Matrix I I ℝ} {u v : I → ℝ}

def Critical (L : Matrix J I ℝ) (H : Matrix I I ℝ) (u : I → ℝ) :=
  ∀ v, L *ᵥ v = 0 → v ⬝ᵥ (H *ᵥ u) = 0

theorem quad_dot (H : Matrix I I ℝ) (u : I → ℝ) :
    quad H u = u ⬝ᵥ (H *ᵥ u) := quad_as_mulVec H u

theorem quad_ray (hs : Hᵀ = H) (u v : I → ℝ) (t : ℝ) :
    quad H (u + t • v) =
      quad H u + (2 * (v ⬝ᵥ (H *ᵥ u)))*t + quad H v * t^2 := by
  have hc : u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hs,dotProduct_comm]
  simp only [quad_dot,Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,hc]
  ring

theorem critical_minimum (hs : Hᵀ = H)
    (h : ∀ z, L *ᵥ z = L *ᵥ u → quad H u ≤ quad H z) : Critical L H u := by
  intro v hv
  let f := fun t : ℝ => quad H u + (2 * (v ⬝ᵥ (H *ᵥ u))) * t + quad H v * t^2
  have hm : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change f 0 ≤ f t
    rw [show f 0 = quad H u by simp [f],show f t = _ from (quad_ray hs u v t).symm]
    exact h _ (by rw [Matrix.mulVec_add,Matrix.mulVec_smul,hv,smul_zero,add_zero])
  have hd := ((hasDerivAt_const (0:ℝ) (quad H u)).add
    ((hasDerivAt_id' (0:ℝ)).const_mul (2 * (v ⬝ᵥ (H *ᵥ u))))).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (quad H v))
  have he := hm.hasDerivAt_eq_zero hd
  simpa using he

theorem Critical.multiplier [Fintype J] [DecidableEq J] (h : Critical L H u)
    {R : Matrix I J ℝ} (hr : L * R = 1) :
    H *ᵥ u = Lᵀ *ᵥ (Rᵀ *ᵥ (H *ᵥ u)) := by
  let v := H *ᵥ u - Lᵀ *ᵥ (Rᵀ *ᵥ (H *ᵥ u))
  have hz : L *ᵥ (v - R *ᵥ (L *ᵥ v)) = 0 := by
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hr,Matrix.one_mulVec,sub_self]
  have he := h _ hz
  rw [sub_dotProduct] at he
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  change v ⬝ᵥ (H *ᵥ u - Lᵀ *ᵥ (Rᵀ *ᵥ (H *ᵥ u))) = 0
  rwa [dotProduct_sub,Matrix.dotProduct_mulVec v Lᵀ,Matrix.vecMul_transpose,
    Matrix.dotProduct_mulVec _ Rᵀ,Matrix.vecMul_transpose]

theorem Critical.sub (h : Critical L H u) (g : Critical L H v) : Critical L H (u-v) := by
  intro w hw
  rw [Matrix.mulVec_sub,dotProduct_sub,h w hw,g w hw,sub_zero]

theorem Critical.unique (h : Critical L H u) (g : Critical L H v)
    (he : L *ᵥ u = L *ᵥ v) (hp : ∀ w, L *ᵥ w = 0 → quad H w = 0 → w = 0) :
    u = v := by
  have hz : L *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
  exact sub_eq_zero.mp (hp _ hz ((quad_dot _ _).trans (h.sub g _ hz)))

end KS.Decay
