import KSRefinement.Coarse
import KSRefinement.Stability
import KSRefinement.Cutoffs

/-!
# Transfer from backward trial laws and the pointwise Wilson estimate

The factorization of the two history laws is a disintegration hypothesis.
The uniform bound on their likelihood ratio follows here from the single-step
integration bounds. The good set and (H2) on that set remain analytic inputs.
-/

noncomputable section
open MeasureTheory Real

namespace KS

/-- The terminal marginal and common coarea factors are included in ρ.
ω records a point of the whole history in the coordinates of the tower. -/
structure Backward {X : Type} [MeasurableSpace X] (μ ν : Measure X)
    (A z : ℝ) where
  tower : ShellApprox X A z
  two : 2 ≤ tower.s
  mass : ∀ j, j < tower.steps → ∀ y,
    0 < Transport.integrate (tower.kernel j) (tower.exactWeight j) y ∧
    0 < Transport.integrate (tower.kernel j) (tower.trialWeight j) y
  ω : X → ∀ j, tower.X j
  ρ : Measure X
  exact_int : Integrable (fun u =>
    Transport.likelihood tower.kernel tower.exactWeight tower.steps (ω u)) ρ
  trial_int : Integrable (fun u =>
    Transport.likelihood tower.kernel tower.trialWeight tower.steps (ω u)) ρ
  exact_factor : ∀ s, MeasurableSet s → μ.real s =
    ∫ u in s, Transport.likelihood tower.kernel tower.exactWeight tower.steps (ω u) ∂ρ
  trial_factor : ∀ s, MeasurableSet s → ν.real s =
    ∫ u in s, Transport.likelihood tower.kernel tower.trialWeight tower.steps (ω u) ∂ρ

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {A z : ℝ}

/-- The likelihood is at most two as soon as z ≥ A ≥ 2. -/
theorem Backward.dominate (D : Backward μ ν A z) (hA : 2 ≤ A) (hz : A ≤ z) :
    ∀ s, MeasurableSet s → μ.real s ≤ A * ν.real s := by
  let S := D.tower
  let r := 2 * (S.B + S.D / (S.s ^ 2 - 1)) * (S.a * S.s ^ S.steps) ^ 2 / (S.s ^ 2 - 1)
  have hs : 2 ≤ S.s := D.two
  have hr : r ≤ 1/2 := by
    unfold r
    rw [S.final_mesh, sq (exp (-z)), ← exp_add, show -z + -z = -(2*z) by ring,
      exp_neg, ← div_eq_mul_inv]
    have hd : 3 ≤ S.s ^ 2 - 1 := by nlinarith
    apply (div_le_iff₀ (by linarith : 0 < S.s ^ 2 - 1)).mpr
    apply (div_le_iff₀ (exp_pos _)).mpr
    have ht := mul_le_mul_of_nonneg_right hd (exp_pos (2*z)).le
    linarith [S.prefactor, add_one_le_exp (2*z)]
  have he : exp r ≤ A := by
    have hb := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    exact (exp_le_exp.mpr hr).trans (by linarith)
  have h := S.shell.backward_likelihood S.ratio S.seed S.cost S.seed_le S.step_le D.mass
  intro s hs'
  have hle := integral_mono D.exact_int.integrableOn
    (D.trial_int.integrableOn.const_mul (exp r)) (μ := D.ρ.restrict s) (fun u => h.upper (D.ω u))
  rw [integral_const_mul, ← D.exact_factor _ hs', ← D.trial_factor _ hs'] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right he measureReal_nonneg)

/-- On the good set, supply the linear discrepancy from (T2) and the
deterministic comparison (H2) separately, with δ=b^(1/10). -/
def Good (A c y z err : ℝ) : Prop :=
  let b := exp (-y)
  let δ := exp (-y/10)
  ∃ M mismatch : ℝ, 1 ≤ M ∧ M ≤ A * exp (10*z) ∧
    mismatch ≤ M * exp (-9*y/100) ∧
    (b^2 ≤ δ → δ * (1 + M)^(1000000:ℕ) ≤ c →
    err ≤ exp (A * (1+M)^(1000000:ℕ)) *
      (mismatch + δ ^ (17/100:ℝ) + b * δ ^ (-53/100:ℝ) + b^2 * δ ^ (-1265/1000:ℝ)))

theorem Good.bound {c y err : ℝ} (h : Good A c y z err) (hA : 1 ≤ A)
    (window : TimeWindow A c y z 1000000)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    err ≤ (A+3) * growth (Stability.amplitude A) y z := by
  obtain ⟨M, e, hlo, hhi, hT, hH⟩ := h
  apply Stability.reduce hA hy hz hlo hhi
  obtain ⟨hlo', hhi'⟩ := window M hlo hhi
  have hstep := hH hlo' hhi'
  obtain ⟨h₁, h₂, h₃⟩ := h2_powers y
  rw [h₁, h₂, h₃] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hT le_rfl) le_rfl) le_rfl) (exp_pos _).le)

structure ObservableData (P : Parameters) (y z : ℝ) (μ : Measure X) (F G : X → ℝ) where
  regular : Regular μ P z
  trial : Measure X
  trial_prob : IsProbabilityMeasure trial
  backwards : Backward regular.law trial P.A z
  success : Set X
  measurable : MeasurableSet success
  small : trial.real successᶜ ≤ P.A * rare P.c z
  compare : ∀ u ∈ success, Good P.A P.c y z |F u - G u|

/-- Version of (L2) with the exceptional-set constants retained. -/
theorem ObservableData.bound {P : Parameters} {y t : ℝ} {F G : X → ℝ}
    [IsProbabilityMeasure μ] (D : ObservableData P y z μ F G)
    (ht : TailBound P t) (htz : t ≤ z) (hzy : z ≤ y) (hA : 2 ≤ P.A) (hz : P.A ≤ z)
    (window : TimeWindow P.A P.c y z 1000000)
    (hF : Measurable F) (hG : Measurable G) (bF : ∀ u, |F u| ≤ 1) (bG : ∀ u, |G u| ≤ 1) :
    (∫ u, |F u - G u| ∂μ) ≤ obsCost P.A (Stability.amplitude P.A) P.c y z := by
  letI := D.regular.prob
  have ha : 0 ≤ P.A := zero_le_one.trans P.hA
  have hz₀ := ha.trans hz
  have hcost : 0 ≤ (P.A+3) * growth (Stability.amplitude P.A) y z := by
    unfold growth
    positivity
  have hb (u) : |F u - G u| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (bF u) (bG u)).trans (by norm_num))
  have h := Comparison.observable_error_le D.regular.measurable D.regular.conditional
    (D.backwards.dominate hA hz) (Comparison.integrable_unit μ hF bF)
    (Comparison.integrable_unit μ hG bG) hb D.measurable hcost
    (fun u hu => (D.compare u hu).bound P.hA window (hz₀.trans hzy) hz₀)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (ht.2 z _ htz D.regular.failures) (mul_le_mul_of_nonneg_left D.small ha))
    zero_le_two))

end KS
