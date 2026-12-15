import KSRefinement.ConstraintExchange
import KSRefinement.YMGaussian

/-!
# The Gaussian on the normal directions

The auxiliary variable has one independent coordinate per constraint.
Taking the inverse square root of the Gram matrix identifies its
squared norm with the squared norm of the normal projection.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Matrix Real
open scoped NNReal ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem mass_gram (A : Matrix X Y ℝ) (v : Y → ℝ) :
    mass (A *ᵥ v) = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  simp only [mass,dotProduct,pow_two]

variable [DecidableEq Y] {L : Matrix Y X ℝ} {g : ℝ}

/-- Coordinates in which the auxiliary Gaussian has covariance tI. -/
structure NormalCoords (L : Matrix Y X ℝ) (D : Matrix Y Y ℝ) : Prop where
  positive : 0 < D.det
  volume : D.det = gramWeight L
  norm : ∀ v, mass (D *ᵥ v) = mass (normal L *ᵥ v)

theorem normal_coords (h : Gap g (L*Lᵀ)) (hg : 0 < g) :
    ∃ D, NormalCoords L D := by
  have hs (i j : Y) : (L*Lᵀ) i j = (L*Lᵀ) j i := by
    rw [← Matrix.transpose_apply (L*Lᵀ) j i,Matrix.transpose_mul,Matrix.transpose_transpose]
  obtain ⟨S,D,_,_,hS,hG,hD,_,_⟩ := spectral_resolvent hg h hs
  have he : D = S⁻¹ := (Matrix.inv_eq_right_inv hD).symm
  have hp := hS.det_pos
  have hdet : D.det = S.det⁻¹ := by
    have ha := congrArg Matrix.det hD
    rw [Matrix.det_mul,Matrix.det_one] at ha
    exact eq_inv_of_mul_eq_one_right ha
  have hsym : Sᵀ = S := by
    ext i j
    simpa using Matrix.IsHermitian.apply hS.1 i j
  have ha : Dᵀ * D = (L * Lᵀ)⁻¹ := by
    rw [he,Matrix.transpose_nonsing_inv,hsym,← Matrix.mul_inv_rev,hG]
  have hb : (normal L)ᵀ * normal L = (L * Lᵀ)⁻¹ := by
    rw [normal,Matrix.transpose_mul,gram_inv_symm,Matrix.transpose_transpose,
      Matrix.mul_assoc,← Matrix.mul_assoc L,h.mul_inv hg,Matrix.mul_one]
  refine ⟨D,⟨by rw [hdet]; exact inv_pos.mpr hp,?_,?_⟩⟩
  · rw [hdet,gramWeight,← hG,Matrix.det_mul,← pow_two,Real.sqrt_sq hp.le]
  intro v
  rw [mass_gram,mass_gram (normal L),ha,hb]

def normalDensity (L : Matrix Y X ℝ) (t : ℝ≥0) (v : Y → ℝ) :=
  gramWeight L * ((√(2 * Real.pi * t))⁻¹ ^ Fintype.card Y *
    Real.exp ((-(2 * (t : ℝ))⁻¹) * mass (normal L *ᵥ v)))

theorem NormalCoords.density {D : Matrix Y Y ℝ} (h : NormalCoords L D)
    (t : ℝ≥0) (v : Y → ℝ) :
    normalDensity L t v = D.det * Shell.density t (D *ᵥ v) := by
  rw [normalDensity,h.volume,Shell.density_eq,show Shell.squares (D *ᵥ v) = _ from h.norm v]

theorem NormalCoords.measurable {D : Matrix Y Y ℝ} (h : NormalCoords L D)
    (t : ℝ≥0) : Measurable (normalDensity L t) := by
  have hc : Continuous (Shell.density (J := Y) t) :=
    continuous_iff_continuousAt.mpr fun x => (Shell.density_deriv t x).continuousAt
  rw [funext (h.density t)]
  exact measurable_const.mul (hc.measurable.comp
    (Matrix.toLin' D).continuous_of_finiteDimensional.measurable)

end KS.Decay
