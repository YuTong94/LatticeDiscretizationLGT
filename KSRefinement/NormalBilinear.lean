import KSRefinement.Reconstruction
import KSRefinement.PolarMatrix

/-!
# Integrability of bilinear combinations of normal fields

The two linear maps may use the same normal coordinates. There is
no independence condition between their outputs.
-/
noncomputable section
namespace KS.Reconstruction
open MeasureTheory Finset
open scoped Classical
variable {I J : Type} [Fintype I]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem normal_expansion (x : I → ℝ) : ∑ i, x i • Flat.unit i = x := by
  funext j
  simp [Flat.unit,Pi.single_apply]

theorem bilinear_integrable (B : E →L[ℝ] F →L[ℝ] (J → ℝ))
    (L : (I → ℝ) →L[ℝ] E) (M : (I → ℝ) →L[ℝ] F) (e : J) :
    Integrable (fun x => B (L x) (M x) e) (normals I) := by
  let c (i j : I) := B (L (Flat.unit j)) (M (Flat.unit i)) e
  have he : (fun x => B (L x) (M x) e) =
      fun x => ∑ i, ∑ j, c i j * (x i * x j) := by
    funext x
    conv_lhs => rw [← normal_expansion x]
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,c]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  exact integrable_quadratic c

end KS.Reconstruction
