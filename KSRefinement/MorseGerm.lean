import KSRefinement.HaarNormalization

/-!
# Dependence of the Morse substitution on the germ of the energy

Equality near a point gives equality of Hessians along all sufficiently
short segments. This identifies the averaged Hessian, forward map,
its determinant and the entries assigned at the origin.
-/
noncomputable section
namespace KS.Flat
open Decay Metric Filter Topology
open scoped Classical Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}

omit [Fintype I] in
theorem hessian_germ (h : f =ᶠ[𝓝 x] g) : hessian f =ᶠ[𝓝 x] hessian g := by
  filter_upwards [(h.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)] with y hy
  unfold hessian
  rw [hy]

theorem matrix_germ (h : f =ᶠ[𝓝 x] g) :
    morseMatrix f x =ᶠ[𝓝 0] morseMatrix g x := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (hessian_germ h)
  filter_upwards [Smooth.near_zero (E := I → ℝ) hr] with v hv
  ext i j
  simp only [morseMatrix,morseAverage,Matrix.of_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht' : dist (x+t • v) x < r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  dsimp only
  rw [show hessian f (x+t • v) = hessian g (x+t • v) from hh ht']

theorem map_germ (h : f =ᶠ[𝓝 x] g) :
    morseMap f x =ᶠ[𝓝 0] morseMap g x := by
  filter_upwards [matrix_germ h] with v hv
  rw [morseMap,morseMap,morseRoot,morseRoot,hv]

theorem det_germ (h : f =ᶠ[𝓝 x] g) :
    morseDet f x =ᶠ[𝓝 0] morseDet g x := by
  filter_upwards [(map_germ h).fderiv (𝕜 := ℝ)] with v hv
  unfold morseDet jacobian
  rw [hv]

theorem log_germ (h : f =ᶠ[𝓝 x] g) (i : I) :
    morseLogEntry f x 0 i = morseLogEntry g x 0 i := by
  have hh (F : (I → ℝ) → ℝ) : morseRemainder F x 0 = 0 := by
    simp only [morseRemainder,morseCorrection,Matrix.mulVec_zero]
    rw [show Matrix.of (fun (i _ : I) => (0 : I → ℝ) i) = (0 : Matrix I I ℝ) from rfl,
      Matrix.mul_zero]
  rw [morseLogEntry,morseLogEntry,(matrix_germ h).eq_of_nhds,hh,hh]

end KS.Flat
