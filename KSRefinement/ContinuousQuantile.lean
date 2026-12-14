import KSRefinement.ShellTilt

/-!
# Measurable transport between two continuous one-dimensional laws

The shift inequalities bound both inverse problems on explicit closed
intervals. All parameters from previous coordinates remain measurable.
-/

noncomputable section
namespace KS.Quantile
open MeasureTheory Set

def mass (μ : Measure ℝ) (r : ℝ) := μ.real (Iic r)

structure Full (μ : Measure ℝ) : Prop where
  ac : μ ≪ volume
  lower : volume ≪ μ

variable {μ ν : Measure ℝ}

theorem Full.continuous [IsFiniteMeasure μ] (h : Full μ) : Continuous (mass μ) := by
  haveI : NoAtoms μ := ⟨fun x => h.ac (measure_singleton x)⟩
  have hi := integrable_const (μ := μ) (1 : ℝ)
  have he (x : ℝ) : mass μ x = (∫ _ in (0:ℝ)..x, (1 : ℝ) ∂μ) + mass μ 0 := by
    rw [← intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn) (hi.integrableOn)]
    simp [mass, setIntegral_const]
  rw [funext he]
  exact (hi.continuous_primitive _).add continuous_const

theorem Full.strict [IsFiniteMeasure μ] (h : Full μ) : StrictMono (mass μ) := by
  intro a b hab
  have hp : 0 < μ.real (Ioc a b) := by
    refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
    intro hz
    have he := h.lower ((measureReal_eq_zero_iff (μ := μ) (s := Ioc a b)).mp hz)
    rw [Real.volume_Ioc] at he
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' he
  unfold mass
  rw [← Iic_union_Ioc_eq_Iic hab.le, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  exact lt_add_of_pos_right _ hp

variable {P : Type} [MeasurableSpace P] {ρ : P → Measure ℝ} {d : ℝ}

structure Between (μ : Measure ℝ) (ρ : P → Measure ℝ) (d : ℝ) : Prop where
  base : Full μ
  target : ∀ a, Full (ρ a)
  measurable : ∀ r, Measurable fun a => mass (ρ a) r
  radius : 0 ≤ d
  sandwich : ∀ a r, mass μ (r - d) ≤ mass (ρ a) r ∧ mass (ρ a) r ≤ mass μ (r + d)

namespace Between
variable [∀ a, IsFiniteMeasure (ρ a)] (h : Between μ ρ d)

include h in
theorem solve (a : P) (z : ℝ) :
    ∃ y, y ∈ Icc (z-d) (z+d) ∧ mass (ρ a) y = mass μ z := by
  have h₀ := (h.sandwich a (z-d)).2
  have h₁ := (h.sandwich a (z+d)).1
  rw [sub_add_cancel] at h₀
  rw [add_sub_cancel_right] at h₁
  exact intermediate_value_Icc (by linarith [h.radius] : z-d ≤ z+d)
    (h.target a).continuous.continuousOn ⟨h₀,h₁⟩

def draw (a : P) (z : ℝ) := (h.solve a z).choose

theorem deviation (a : P) (z : ℝ) : |h.draw a z - z| ≤ d := by
  have hs : h.draw a z ∈ Icc (z-d) (z+d) := (h.solve a z).choose_spec.1
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2]

theorem draw_le (a : P) (z r : ℝ) :
    h.draw a z ≤ r ↔ mass μ z ≤ mass (ρ a) r := by
  rw [← (h.target a).strict.le_iff_le (a := h.draw a z) (b := r)]
  exact iff_of_eq (congrArg (· ≤ mass (ρ a) r) (h.solve a z).choose_spec.2)

variable [IsFiniteMeasure μ]

theorem measurable_draw : Measurable (Function.uncurry h.draw) := by
  apply measurable_of_Iic
  intro r
  have he : Function.uncurry h.draw ⁻¹' Iic r =
      {p : P × ℝ | mass μ p.2 ≤ mass (ρ p.1) r} := by
    ext p
    exact h.draw_le p.1 p.2 r
  rw [he]
  exact measurableSet_le (h.base.continuous.measurable.comp measurable_snd)
    ((h.measurable r).comp measurable_fst)

theorem preserves (a : P) : MeasurePreserving (h.draw a) μ (ρ a) := by
  have hm : Measurable (h.draw a) :=
    h.measurable_draw.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, Measure.ext_of_Iic _ _ fun r => ?_⟩
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (by linarith [h.radius] : r-d ≤ r+d)
    h.base.continuous.continuousOn (show mass (ρ a) r ∈ _ from h.sandwich a r)
  have he : h.draw a ⁻¹' Iic r = Iic z := by
    ext x
    change h.draw a x ≤ r ↔ x ≤ z
    rw [h.draw_le,← hz,h.base.strict.le_iff_le]
  rw [Measure.map_apply hm measurableSet_Iic, he]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top (ρ a) _)).mp hz

end Between
end KS.Quantile
