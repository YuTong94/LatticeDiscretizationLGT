import KSRefinement.MaximalInterval

/-!
# Integrating a uniform expectation bound over time
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open Filter
variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [SFinite μ]

theorem MeanBound.integral {F : ℝ → Ω → ℝ}
    (hc : Continuous (fun p : ℝ × Ω => F p.1 p.2))
    (h : ∀ t ∈ Icc (0:ℝ) 1, MeanBound μ (F t) b) :
    MeanBound μ (fun x => ∫ t in (0:ℝ)..1, F t x) b := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have ht : ∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  haveI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨ht.mono fun t h' => (h t h').int, ?_⟩
    have hm := hc.stronglyMeasurable.norm.integral_prod_right' (ν := μ)
    refine (integrable_const b).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ht] with t ht'
    have he (x) : ‖F t x‖ = F t x := Real.norm_of_nonneg ((h t ht').nn x)
    change ‖∫ x, ‖F t x‖ ∂μ‖ ≤ b
    simp_rw [he]
    rw [Real.norm_of_nonneg (integral_nonneg (h t ht').nn)]
    exact (h t ht').bound
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine ⟨fun x => integral_nonneg_of_ae (ht.mono (fun t hh => (h t hh).nn x)),
    hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  refine (integral_mono_ae hi.integral_prod_left (integrable_const b)
    (ht.mono fun t hh => (h t hh).bound)).trans ?_
  simp [ν,setIntegral_const,Real.volume_real_Ioc]

end KS.Maximal
