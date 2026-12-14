import KSRefinement.DiskBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Finite matrices on a complex ball

Only the input norm in the a priori estimate needs to control high
frequencies. Its comparison constant with the ambient norm can depend on
the dimension. The radius of invertibility does not use that constant.
-/

noncomputable section
namespace KS.Disk
open Metric

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {x z : E} {R A B : ℝ}

theorem operator {T : E → F →L[ℂ] G}
    (h : ∀ v, DifferentiableAt ℂ (fun u => T u v) z) : DifferentiableAt ℂ T z := by
  let b := Module.finBasis ℂ F
  let L := fun i => ContinuousLinearMap.smulRightL ℂ F G
    ((b.coord i).toContinuousLinearMap)
  have ht : T = fun u => ∑ i, L i (T u (b i)) := by
    funext u
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.sum_apply]
    change T u v = ∑ i, b.repr v i • T u (b i)
    simp only [← map_smul,← map_sum,b.sum_repr]
  rw [ht]
  exact DifferentiableAt.sum fun i _ => (L i).differentiableAt.comp z (h _)

def inverseRadius (R A B : ℝ) := shrink R A (1 / (2 * B))

theorem inverseRadius_pos (hr : 0 < R) (ha : 0 < A) (hb : 0 < B) :
    0 < inverseRadius R A B := positive hr ha (by positivity)

variable {T : E → F →L[ℂ] F} {D : F → ℝ}

omit [FiniteDimensional ℂ F] in
theorem persist (hr : 0 < R) (ha : 0 < A) (hb : 0 < B) (hd : ∀ v, 0 ≤ D v)
    (ht : ∀ u ∈ ball x R, DifferentiableAt ℂ T u)
    (hu : ∀ u ∈ ball x R, ∀ v, ‖T u v‖ ≤ A * D v)
    (hl : ∀ v, D v ≤ B * ‖T x v‖)
    (hz : z ∈ ball x (inverseRadius R A B)) (v : F) :
    D v ≤ 2 * B * ‖T z v‖ := by
  have hh := difference (f := fun w => T w v) hr ha (by positivity : 0 < 1/(2*B)) (hd v)
    (fun _ h => (ht _ h).clm_apply (differentiableAt_const v)) (fun _ h => hu _ h v) hz
  have hs := norm_sub_norm_le (T x v) (T z v)
  rw [norm_sub_rev] at hs
  have h := mul_le_mul_of_nonneg_left (hs.trans hh) hb.le
  rw [← mul_assoc B (1/(2*B)),show B*(1/(2*B)) = 1/2 by field_simp; ring] at h
  linarith only [h,hl v]

theorem unit_of_bound {S : F →L[ℂ] F} (hd : ∀ v, ‖v‖ ≤ D v)
    (h : ∀ v, D v ≤ B * ‖S v‖) : IsUnit S := by
  haveI := FiniteDimensional.complete ℂ F
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  have hi : Function.Injective S := by
    intro v w e
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa [map_sub,e] using (hd _).trans (h (v-w))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp (show Function.Injective S.toLinearMap from hi)⟩

end KS.Disk
