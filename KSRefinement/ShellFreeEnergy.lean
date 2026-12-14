import KSRefinement.PureExpansion

/-!
# Termwise thermodynamic integration

This gives the volume-linear remainder in §4.4 for the extended
polynomial perturbation of independent Gaussians. The proof never
expands the exponential of the perturbation.
-/
noncomputable section
namespace KS.Shell
open Set Filter MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

def Expansion (k : ℕ) (C : ℝ) (f : ℝ≥0 → ℝ) :=
  0 ≤ C ∧ ∃ a : ℕ → ℝ, (∀ j, |a j| ≤ C) ∧ ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ 1 →
    |f t - ∑ j ∈ range k, (t:ℝ)^j * a j| ≤ C * (t:ℝ)^k

variable {k L r : ℕ} {C D : ℝ}

theorem interval_bound {f : ℝ → ℝ} (h : ∀ u ∈ Icc (0:ℝ) 1, |f u| ≤ C) :
    |∫ u in (0:ℝ)..1, f u| ≤ C := by
  have hi (u) (hu : u ∈ uIoc (0:ℝ) 1) : ‖f u‖ ≤ C := by
    rw [uIoc_of_le zero_le_one] at hu
    exact (Real.norm_eq_abs _).le.trans (h u ⟨hu.1.le,hu.2⟩)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hi

theorem Approx.integrate {f : Test} (h : Approx k C f)
    (hc : ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ 1 → Continuous fun u => f u t) :
    Expansion k C (fun t => ∫ u in (0:ℝ)..1, f u t) := by
  obtain ⟨hp,a,ha,hb,hr⟩ := h
  refine ⟨hp,fun j => ∫ u in (0:ℝ)..1, a j u,
    fun j => interval_bound (hb j),fun t ht ht' => ?_⟩
  have h₁ (j : ℕ) : Continuous fun u => (t:ℝ)^j * a j u := continuous_const.mul (ha j)
  have h₂ : Continuous fun u => partialSum a k u t :=
    continuous_finset_sum _ fun j _ => h₁ j
  have h₃ := interval_bound (f := fun u => f u t - partialSum a k u t)
    (fun u hu => hr u hu t ht ht')
  rw [intervalIntegral.integral_sub ((hc t ht ht').intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _)] at h₃
  unfold partialSum at h₃
  rw [intervalIntegral.integral_finset_sum (fun j _ => (h₁ j).intervalIntegrable _ _)] at h₃
  simp_rw [intervalIntegral.integral_const_mul] at h₃
  exact h₃

theorem Bounded.continuous_energy {X : Type} [MeasurableSpace X] {V : X → ℝ}
    (h : Bounded V) (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous fun u => ∫ x, V x ∂tilt μ V u := by
  let Y := fun x => -V x
  have hi (u : ℝ) : u ∈ interior (integrableExpSet Y μ) :=
    mem_interior_iff_mem_nhds.mpr (Eventually.of_forall (h.integrable_weight μ))
  have hc : Continuous (deriv (cgf Y μ)) :=
    continuous_iff_continuousAt.mpr fun u => (analyticAt_cgf (hi u)).deriv.continuousAt
  refine hc.neg.congr fun u => ?_
  change -deriv (cgf Y μ) u = _
  rw [deriv_cgf (hi u),h.tilt_integral]
  change -((∫ x, -V x * weight V u x ∂μ) / Z μ V u) = _
  simp_rw [neg_mul,integral_neg,neg_div,neg_neg,mul_comm (V _)]

variable {J : Type} [Fintype J] [DecidableEq J] {v : ℕ → Row J → ℝ}

def freeEnergy (V : Family J) (t : ℝ≥0) := -log (Z (law J t) (V t) 1)

theorem Perturbation.logarithm (h : Perturbation v L r C D) (hk : 2*k ≤ r+1) :
    Expansion k ((C + Fintype.card J * D) * energyCost L D k) (freeEnergy (potential v L)) := by
  have a := (h.energy hk).integrate (fun t _ _ => (h.bounded t).continuous_energy _)
  have he : freeEnergy (potential v L) =
      fun t => ∫ u in (0:ℝ)..1, expect (potential v L) (potential v L t) u t :=
    funext fun t => thermodynamic (h.bounded t) _
  rw [he]
  exact a

theorem fifth_order (D : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] (v : ℕ → Row J → ℝ),
      Perturbation v 5 9 (Fintype.card J * D) D →
      Expansion 5 (A * Fintype.card J) (freeEnergy (potential v 5)) := by
  let a := 2 * D * energyCost 5 D 5
  refine ⟨max 1 a,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun J _ _ v h => ?_⟩
  have he : (Fintype.card J * D + Fintype.card J * D) * energyCost 5 D 5 ≤
      max 1 a * Fintype.card J := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 a) (Nat.cast_nonneg _))
    exact le_of_eq (by unfold a; ring)
  obtain ⟨hc,b,hb,hr⟩ := h.logarithm (k := 5) (by decide)
  exact ⟨hc.trans he,b,fun j => (hb j).trans he,fun t ht ht' =>
    (hr t ht ht').trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

end KS.Shell
