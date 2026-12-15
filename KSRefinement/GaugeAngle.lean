import KSRefinement.GaugePeriodic

/-!
# Round-distance version of the global small gauge lemma

The class angle is the geodesic distance from the identity on the unit
three-sphere. Its chord is twice the sine of the half-angle.
-/
noncomputable section
namespace KS.Gauge
open Wilson Cover Axial
open scoped Classical NNReal
variable {m K : ℕ} {a b x y z w : Site} {s A B δ : ℝ}
open Grid Binary
variable {N T k : ℕ} {U : Links} {g : Frame} {F : Fill}

open Real

def classAngle (u : SU2) := arccos (normalizedTrace u)

theorem half_angle (u : SU2) :
    gap u = 2*sin (classAngle u/2) := by
  have hl : 0 ≤ classAngle u := arccos_nonneg _
  have hh : classAngle u ≤ π := arccos_le_pi _
  have h := sin_nonneg_of_nonneg_of_le_pi (div_nonneg hl zero_le_two) (by linarith)
  apply (sq_eq_sq₀ (gap_nonneg _) (by positivity)).mp
  obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_normalizedTrace_le_one u)
  have hc : cos (classAngle u) = normalizedTrace u := cos_arccos h₁ h₂
  have he := cos_two_mul' (classAngle u/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),hc] at he
  rw [gap_sq,cost]
  linarith only [he,sin_sq_add_cos_sq (classAngle u/2)]

theorem chord_angle (u : SU2) :
    gap u ≤ classAngle u ∧ classAngle u ≤ π/2 * gap u := by
  have hl : 0 ≤ classAngle u := arccos_nonneg _
  have hh : classAngle u ≤ π := arccos_le_pi _
  rw [half_angle]
  constructor
  · linarith [sin_le (div_nonneg hl zero_le_two)]
  have h := mul_le_sin (div_nonneg hl zero_le_two) (by linarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h
  linarith

/-- Section 7 on a torus with three independent periods and common
lower bound n. The choice of gauge is only existential. -/
theorem global_small_gauge :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Sides, ∀ n : ℕ, 0 < n → (∀ i, n ≤ p i) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ U, Wrapped p U →
        (∀ x i j, classAngle (face U x i j) ≤ δ) →
        ∃ g, Cyclic p g ∧ ∀ e, classAngle (Axial.gauge g U e) ≤ C * (√δ + 1/n) := by
  obtain ⟨C,hc,h⟩ := small_box
  refine ⟨π/2*C,by positivity,fun p n hn hp δ hd U hu hr => ?_⟩
  obtain ⟨g,hg,hg'⟩ := h p n hn hp δ hd U hu
    (fun x i j => (chord_angle _).1.trans (hr x i j))
  refine ⟨g,hg,fun e => (chord_angle _).2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg' e) (by positivity)

end KS.Gauge
