import KSRefinement.SlicePolynomial

/-!
# Smooth componentwise cutoff in the image of the Morse chart

The scalar map is the identity up to half the cutoff radius. Its
derivatives of each order are bounded independently of the ambient
index set.
-/
noncomputable section
namespace KS.Flat
open Real Metric Set
open scoped Classical

def trim (u t : ℝ) := smoothTransition (2-4*t^2/u^2)*t

namespace trim
variable {t u : ℝ}

theorem smooth (u : ℝ) (n : ℕ) : ContDiff ℝ n (trim u) := by
  apply ContDiff.mul _ contDiff_id
  apply smoothTransition.contDiff.comp
  simp only [div_eq_mul_inv]
  exact contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).mul contDiff_const)

theorem inside (hu : 0 < u) (ht : |t| ≤ u/2) : trim u t = t := by
  rw [trim,smoothTransition.one_of_one_le,one_mul]
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hh
  have he : 4*t^2/u^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

theorem outside (hu : 0 < u) (ht : u ≤ |t|) : trim u t = 0 := by
  rw [trim,smoothTransition.zero_of_nonpos,zero_mul]
  have hh := pow_le_pow_left₀ hu.le ht 2
  rw [sq_abs] at hh
  have he : 2 ≤ 4*t^2/u^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

theorem size (hu : 0 < u) (t : ℝ) : |trim u t| ≤ u := by
  rcases le_total u |t| with ht|ht
  · rw [outside hu ht,abs_zero]
    exact hu.le
  rw [trim,abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans ht

theorem compact (hu : 0 < u) : HasCompactSupport (trim u) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -u) (b := u))
  intro t ht
  exact outside hu (le_of_not_ge fun h => ht (abs_le.mp h))

theorem bound (hu : 0 < u) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ Smooth.Bound n (trim u) C 1 := by
  obtain ⟨C,hc,hh⟩ := Smooth.compact_bounds (compact hu) (smooth u n)
  refine ⟨C,hc,zero_le_one.trans hc,zero_le_one,smooth u n,?_⟩
  intro j hj t
  rw [one_pow,mul_one]
  by_cases ht : t ∈ tsupport (trim u)
  · exact hh j hj t ht
  have he : iteratedFDeriv ℝ j (trim u) t = 0 := by
    by_contra hn
    exact ht (support_iteratedFDeriv_subset (𝕜 := ℝ) j hn)
  rw [he,norm_zero]
  exact zero_le_one.trans hc

end trim

variable {I : Type} [Fintype I] {u : ℝ} {w : I → ℝ}

def trimBox (u : ℝ) (w : I → ℝ) := fun i => trim u (w i)

theorem trimBox_smooth (u : ℝ) (n : ℕ) : ContDiff ℝ n (trimBox (I := I) u) :=
  contDiff_pi.mpr fun _ => (trim.smooth u n).comp (contDiff_apply _ _ _)

theorem trimBox_size (hu : 0 < u) (w : I → ℝ) : ‖trimBox u w‖ ≤ u :=
  (pi_norm_le_iff_of_nonneg hu.le).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact trim.size hu _

theorem trimBox_inside (hu : 0 < u) (hw : ‖w‖ ≤ u/2) : trimBox u w = w := by
  ext i
  exact trim.inside hu ((norm_le_pi_norm w i).trans hw)

end KS.Flat
