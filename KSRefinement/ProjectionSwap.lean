import KSRefinement.NormalGaussian

/-!
# Exchanging just the normal components of two fine fields

The involution preserves Lebesgue measure and the sum of the two
squared norms. It lets the auxiliary event use the original projection
of a full product Gaussian, with no change of basis for the event.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Matrix Real
open scoped ENNReal NNReal

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {P : Matrix X X ℝ}

def mixNormal (P : Matrix X X ℝ) (v w : X → ℝ) := (1-P) *ᵥ v + P *ᵥ w

def swapNormal (P : Matrix X X ℝ) : ((X → ℝ) × (X → ℝ)) →ₗ[ℝ] ((X → ℝ) × (X → ℝ)) where
  toFun z := (mixNormal P z.1 z.2,mixNormal P z.2 z.1)
  map_add' u v := by
    simp only [mixNormal,Prod.fst_add,Prod.snd_add,mulVec_add,Prod.mk_add_mk]
    congr 1 <;> exact add_add_add_comm ..
  map_smul' c u := by
    simp only [mixNormal,Prod.smul_fst,Prod.smul_snd,mulVec_smul,smul_add,
      RingHom.id_apply,Prod.smul_mk]

structure OrthogonalSplit (P : Matrix X X ℝ) : Prop where
  idempotent : P*P = P
  split : ∀ v, mass v = mass ((1-P) *ᵥ v) + mass (P *ᵥ v)

theorem flat_split {L : Matrix Y X ℝ} (hr : L * normal L = 1) :
    OrthogonalSplit (flatProjection L) := by
  refine ⟨?_,fun v => (flat_orthogonal L _ hr v).2⟩
  rw [← normal_projection,Matrix.mul_assoc,← Matrix.mul_assoc L,hr,Matrix.one_mul]

namespace OrthogonalSplit
variable (h : OrthogonalSplit P)
include h

theorem projected (v w : X → ℝ) : P *ᵥ mixNormal P v w = P *ᵥ w := by
  rw [mixNormal,mulVec_add,mulVec_mulVec,mulVec_mulVec,Matrix.mul_sub,
    Matrix.mul_one,h.idempotent,sub_self,zero_mulVec,zero_add]

theorem kernel (v w : X → ℝ) : (1-P) *ᵥ mixNormal P v w = (1-P) *ᵥ v := by
  rw [sub_mulVec,one_mulVec,h.projected,mixNormal,add_sub_cancel_right]

theorem involution : Function.Involutive (swapNormal P) := by
  rintro ⟨v,w⟩
  change (mixNormal P (mixNormal P v w) (mixNormal P w v),
    mixNormal P (mixNormal P w v) (mixNormal P v w)) = (v,w)
  have he (x y : X → ℝ) : mixNormal P (mixNormal P x y) (mixNormal P y x) = x := by
    rw [mixNormal,h.kernel,h.projected,sub_mulVec,one_mulVec,sub_add_cancel]
  rw [he,he]

set_option synthInstance.maxSize 1024 in
theorem preserving : MeasurePreserving (swapNormal P) (volume.prod volume) (volume.prod volume) :=
  linear_involution_preserving (E := (X → ℝ) × (X → ℝ)) (volume.prod volume)
    (swapNormal P) h.involution

theorem normal_mass (v w : X → ℝ) :
    mass (P *ᵥ mixNormal P v w) + mass (mixNormal P w v) = mass (P *ᵥ v) + mass w := by
  rw [h.projected,h.split (mixNormal P w v),h.kernel,h.projected,h.split w]
  ring

theorem normal_density (t : ℝ≥0) (v w : X → ℝ) :
    exp (-(2*(t:ℝ))⁻¹ * mass (P *ᵥ mixNormal P v w)) * Shell.density t (mixNormal P w v) =
    exp (-(2*(t:ℝ))⁻¹ * mass (P *ᵥ v)) * Shell.density t w := by
  rw [Shell.density_eq,Shell.density_eq,mul_left_comm,mul_left_comm (exp _)
    ((√(2*Real.pi*(t:ℝ)))⁻¹ ^ Fintype.card X),← exp_add,← exp_add,← mul_add,← mul_add]
  rw [show Shell.squares (mixNormal P w v) = mass (mixNormal P w v) from rfl,
    show Shell.squares w = mass w from rfl,h.normal_mass]

end OrthogonalSplit
end KS.Decay
