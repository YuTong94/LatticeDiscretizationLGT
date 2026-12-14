import KSRefinement.ElectricMoment

/-!
# Two-sided link rotations of the free evolution

Every link can be multiplied independently on either side. The
commutation on polynomials determines each continuous heat row.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory Set

variable {N : ℕ}

def pullCF {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (r : C(X,Y)) :
    C(Y,ℂ) →L[ℂ] C(X,ℂ) where
  toFun f := f.comp r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (r.compRightContinuousMap ℂ).continuous

theorem rotate_cont (L R : Config N) : Continuous (rotate L R) :=
  (continuous_const.mul continuous_id).mul continuous_const

def pullRot (L R : Config N) : CF N →L[ℂ] CF N := pullCF ⟨rotate L R,rotate_cont L R⟩

theorem pullRot_surjective (L R : Config N) : Function.Surjective (pullRot L R) := by
  intro f
  refine ⟨pullRot L⁻¹ R⁻¹ f,ContinuousMap.ext fun U => ?_⟩
  change f (L⁻¹ * (L * U * R) * R⁻¹) = f U
  simp [← mul_assoc]

variable [NeZero N]

theorem pullRot_pair (L R : Config N) (f g : CF N) :
    avg N (pullRot L R f * pullRot L R g) = avg N (f*g) := by
  rw [avg_eq,avg_eq]
  change (∫ U, (f*g) (L * U * R) ∂spatialHaar N) = _
  exact (integral_mul_left_eq_self (μ := spatialHaar N) (fun V => (f*g) (V*R)) L).trans
    (integral_mul_right_eq_self (fun V => (f*g) V) R)

namespace Family
variable {G t : ℝ} {hG : 0 < G} (P : Family N hG 0)

def functional (U : Config N) (s : ℝ) : CF N →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ U).comp (P.S s)

theorem moments (U : Config N) : ElectricMoments G (P.functional U) :=
  fun _ _ ht => P.generator (electric_graph (mon_mem le_rfl) G) U ht

theorem rotated_moments (U L R : Config N) :
    ElectricMoments G (fun s => (P.functional U s).comp (pullRot L R)) := by
  intro w t ht
  have he : Graph G 0 (pullRot L R (wordCF w)) (pullRot L R (energyCF G w)) := by
    have h := electric_graph (rotate_mem (mon_mem (w := w) le_rfl) L R) G
    refine ⟨h.domain,?_⟩
    exact h.eq.trans (electric_rotate (mon_mem le_rfl) _ _ _)
  exact P.generator he U ht

theorem free_rotation (ht : 0 ≤ t) (L R : Config N) (f : CF N) (U : Config N) :
    P.S t (pullRot L R f) U = P.S t f (rotate L R U) := by
  have hz : (P.functional U 0).comp (pullRot L R) = P.functional (rotate L R U) 0 := by
    ext g : 1
    simp [functional]
    rfl
  exact DFunLike.congr_fun ((P.rotated_moments U L R).unique (P.moments _) hz ht) f

theorem free_rotate (ht : 0 < t) (L R U V : Config N) :
    P.k t (L*U*R) (L*V*R) = P.k t U V := by
  have he : pullRot L R ((P.K t).curry (L*U*R)) = (P.K t).curry U := by
    apply row_ext
    intro f
    obtain ⟨p,rfl⟩ := pullRot_surjective L R f
    rw [pullRot_pair,← Kernel.apply,← Kernel.apply,← P.at_pos ht]
    exact (P.free_rotation ht.le L R p U).symm
  exact congrArg Complex.re (DFunLike.congr_fun he V)

theorem free_right (ht : 0 < t) (R U V : Config N) :
    P.k t (U*R) (V*R) = P.k t U V := by
  simpa only [one_mul] using P.free_rotate ht 1 R U V

theorem free_left (ht : 0 < t) (L U V : Config N) :
    P.k t (L*U) (L*V) = P.k t U V := by
  simpa only [mul_one] using P.free_rotate ht L 1 U V

end Family
end KS.Hamiltonian.Poly
