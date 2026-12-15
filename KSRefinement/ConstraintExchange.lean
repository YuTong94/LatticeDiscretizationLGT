import KSRefinement.RectifiedIntegral

/-!
# Disintegration by exchanging the constraint with an auxiliary variable

For a right inverse R of L the map (x,b) ↦ (Kx+Rb,Lx) is a linear
involution. It preserves product Lebesgue measure. Starting with an
independent density on b turns this into an exact integral on the
full fine space, with no basis choice on the kernel of L.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory
open scoped Matrix ENNReal

theorem linear_involution_preserving {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (A : E →ₗ[ℝ] E) (h : Function.Involutive A) :
    MeasurePreserving A μ μ := by
  have hi : A.comp A = LinearMap.id := LinearMap.ext h
  have hs : LinearMap.det A * LinearMap.det A = 1 := by
    rw [← LinearMap.det_comp,hi,LinearMap.det_id]
  have ha : |LinearMap.det A| = 1 := by
    rcases sq_eq_one_iff.mp (by rw [pow_two]; exact hs : LinearMap.det A ^ 2 = 1) with e|e <;>
      simp [e]
  refine ⟨A.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ (left_ne_zero_of_mul_eq_one hs),
    abs_inv,ha,inv_one,ENNReal.ofReal_one,one_smul]

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}

def exchange (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) :
    ((X → ℝ) × (Y → ℝ)) →ₗ[ℝ] ((X → ℝ) × (Y → ℝ)) where
  toFun v := ((1-R*L) *ᵥ v.1 + R *ᵥ v.2,L *ᵥ v.1)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Matrix.mulVec_add,Prod.mk_add_mk]
    rw [add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Matrix.mulVec_smul,smul_add,
      RingHom.id_apply,Prod.smul_mk]

theorem exchange_snd (right : L * R = 1) (x : X → ℝ) (b : Y → ℝ) :
    L *ᵥ ((1-R*L) *ᵥ x + R *ᵥ b) = b := by
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_sub,
    Matrix.mul_one,← Matrix.mul_assoc,right,Matrix.one_mul,sub_self,Matrix.zero_mulVec,
    zero_add,Matrix.one_mulVec]

theorem exchange_involutive (right : L * R = 1) : Function.Involutive (exchange L R) := by
  rintro ⟨x,b⟩
  change ((1-R*L) *ᵥ ((1-R*L) *ᵥ x + R *ᵥ b) + R *ᵥ L *ᵥ x,
    L *ᵥ ((1-R*L) *ᵥ x + R *ᵥ b)) = (x,b)
  rw [exchange_snd right,Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,
    exchange_snd right,add_sub_cancel_right,Matrix.sub_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_mulVec,sub_add_cancel]

theorem exchange_preserving (right : L * R = 1) :
    MeasurePreserving (exchange L R) (volume.prod volume) (volume.prod volume) :=
  linear_involution_preserving _ _ (exchange_involutive right)

theorem exchange_weighted (right : L * R = 1)
    {ρ : (Y → ℝ) → ℝ≥0∞} (hm : Measurable ρ)
    {U : (X → ℝ) → ℝ≥0∞} (hu : Measurable U) :
    (∫⁻ b, ρ b) * (∫⁻ x, U x) = ∫⁻ b, ∫⁻ y, ρ (L *ᵥ y) * U ((1-R*L) *ᵥ y + R *ᵥ b) := by
  let H (v : (X → ℝ) × (Y → ℝ)) := ρ v.2 * U v.1
  have hH : Measurable H := (hm.comp measurable_snd).mul (hu.comp measurable_fst)
  have he := exchange_preserving right
  have hi := he.lintegral_comp hH
  rw [lintegral_prod_symm (fun v => H (exchange L R v)) (hH.comp he.measurable).aemeasurable,
    lintegral_prod _ hH.aemeasurable] at hi
  refine Eq.trans ?_ hi.symm
  rw [← lintegral_const_mul _ hu]
  exact lintegral_congr fun x => by
    dsimp only [H]
    rw [lintegral_mul_const _ hm]

end KS.Decay
