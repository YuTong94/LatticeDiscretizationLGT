import KSRefinement.ClusterComplete
import KSRefinement.AbsoluteRows

/-!
# Substituting a bounded family into an absolutely summable array

This is the linear map behind the compression of all path derivatives.
The target may be any real Banach space, including the infinite-cover
diameter norm for a prescribed list of derivative locations.
-/

noncomputable section
namespace KS.Rooted

variable {I E : Type} [NormedAddCommGroup E]

structure Series (I E : Type) [NormedAddCommGroup E] where
  term : I → E
  cost : ℝ
  nonneg : 0 ≤ cost
  bound : ∀ i, ‖term i‖ ≤ cost

namespace Series
variable (R : Series I E) [NormedSpace ℝ E]

theorem mass (x : Array₁ I) :
    Mass (fun i => ‖x i • R.term i‖) (R.cost * ‖x‖) := by
  have h : Mass (fun i => |x i|) ‖x‖ :=
    ⟨fun _ => abs_nonneg _,summable_array _,(norm_array _).symm.le⟩
  apply (h.scale R.nonneg).smaller (fun _ => norm_nonneg _)
  intro i
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (R.bound i) (abs_nonneg _)

variable [CompleteSpace E]

theorem summable (x : Array₁ I) : Summable (fun i => x i • R.term i) :=
  (R.mass x).summable.of_norm

def linear : Array₁ I →ₗ[ℝ] E where
  toFun x := ∑' i, x i • R.term i
  map_add' x y := by
    simp only [FunLike.coe_add,Pi.add_apply,add_smul]
    exact (R.summable x).tsum_add (R.summable y)
  map_smul' r x := by
    simp only [FunLike.coe_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      ← smul_smul]
    exact (R.summable x).tsum_const_smul r

def op : Array₁ I →L[ℝ] E := R.linear.mkContinuous R.cost fun x =>
  (norm_tsum_le_tsum_norm (R.mass x).summable).trans (R.mass x).bound

theorem hasSum (x : Array₁ I) : HasSum (fun i => x i • R.term i) (R.op x) :=
  (R.summable x).hasSum

theorem norm_le : ‖R.op‖ ≤ R.cost := LinearMap.mkContinuous_norm_le _ R.nonneg _

end Series
end KS.Rooted
