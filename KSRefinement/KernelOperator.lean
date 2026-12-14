import KSRefinement.UniformSpan

/-!
# Continuous complex kernels on Haar space

The row pairings are continuous linear maps of the kernel in uniform
norm. This lets us integrate the spectral series term by term. Equality
of pairings against all continuous functions determines each row.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory ComplexConjugate
open scoped InnerProductSpace

abbrev CK (N : ℕ) := C(Config N × Config N, ℂ)

variable {N : ℕ} [NeZero N]

theorem intCF (f : CF N) : Integrable (f : Wave N) (spatialHaar N) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def avg (N : ℕ) [NeZero N] : CF N →L[ℂ] ℂ :=
  (innerSL ℂ (liftC N 1)).comp (liftC N)

theorem avg_eq (f : CF N) : avg N f = ∫ U, f U ∂spatialHaar N := by
  change ⟪liftC N 1,liftC N f⟫_ℂ = _
  rw [lift_inner]
  simp [RCLike.inner_apply]

theorem avg_inner (f g : CF N) :
    avg N (star f * g) = ⟪liftC N f,liftC N g⟫_ℂ := by
  rw [avg_eq,lift_inner]
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  change star (f U) * g U = ⟪f U,g U⟫_ℂ
  rw [RCLike.inner_apply,mul_comm]
  rfl

theorem row_ext {p q : CF N} (h : ∀ f : CF N, avg N (p * f) = avg N (q * f)) :
    p = q := by
  have hh := h (star (p-q))
  have hz : avg N (star (p-q) * (p-q)) = 0 := by
    rw [mul_comm,sub_mul,map_sub,hh,sub_self]
  rw [avg_inner,inner_self_eq_zero] at hz
  exact sub_eq_zero.mp (lift_inj _ (hz.trans (map_zero _).symm))

namespace Kernel

omit [NeZero N] in
theorem row_norm (k : CK N) (U : Config N) : ‖k.curry U‖ ≤ ‖k‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun V => k.norm_coe_le_norm (U,V)

def row (U : Config N) : CK N →L[ℂ] CF N :=
  LinearMap.mkContinuous (⟨⟨fun k => k.curry U,fun _ _ => rfl⟩,fun _ _ => rfl⟩ :
    CK N →ₗ[ℂ] CF N) 1 fun k => (row_norm k U).trans_eq (one_mul _).symm

def pair (U : Config N) (f : CF N) : CK N →L[ℂ] ℂ :=
  (avg N).comp (((ContinuousLinearMap.mul ℂ (CF N)).flip f).comp (row U))

theorem pair_eq (U : Config N) (f : CF N) (k : CK N) :
    pair U f k = avg N (k.curry U * f) := rfl

private def act (k : CK N) : CF N →ₗ[ℂ] CF N where
  toFun f := ⟨fun U => avg N (k.curry U * f),(avg N).continuous.comp
    (k.curry.continuous.mul continuous_const)⟩
  map_add' f g := by
    ext U : 1
    change avg N (k.curry U * (f+g)) = _ + _
    rw [mul_add,map_add]
    rfl
  map_smul' c f := by
    ext U : 1
    change avg N (k.curry U * (c • f)) = c • avg N (k.curry U * f)
    rw [mul_smul_comm,map_smul]

def op (k : CK N) : CF N →L[ℂ] CF N :=
  (act k).mkContinuous (‖avg N‖ * ‖k‖) fun f => by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro U
    rw [mul_assoc]
    exact ((avg N).le_opNorm (k.curry U * f)).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (row_norm _ _) (norm_nonneg _))) (norm_nonneg _))

theorem apply (k : CK N) (f : CF N) (U : Config N) :
    op k f U = avg N (k.curry U * f) := rfl

theorem integral (k : CK N) (f : CF N) (U : Config N) :
    op k f U = ∫ V, k (U,V) * f V ∂spatialHaar N := by
  rw [apply,avg_eq]
  rfl

end Kernel
end KS.Hamiltonian.Poly
