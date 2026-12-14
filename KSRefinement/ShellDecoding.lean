import KSRefinement.ShellDomain

/-!
# Decoding a draw of the extended law

On the overlap we use the actual inverse chart. On its complement an
independent trial sample restores the exact marginal. The input normals
retain their joint product law throughout.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Reconstruction
open scoped NNReal ENNReal Classical

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

def corrected (s : Set Ω) (g : Ω → X) (p : Ω × X) : X :=
  if p.1 ∈ s then g p.1 else p.2

theorem corrected_law {μ : Measure Ω} {ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Ω} {g : Ω → X} (hs : MeasurableSet s) (hg : Measurable g)
    (h : ∀ E, MeasurableSet E → μ.real (s ∩ g ⁻¹' E) = μ.real s * ν.real E) :
    MeasurePreserving (corrected s g) (μ.prod ν) ν := by
  have hm : Measurable (corrected s g) :=
    Measurable.ite (measurable_fst hs) (hg.comp measurable_fst) measurable_snd
  refine ⟨hm,Measure.ext fun E he => ?_⟩
  rw [Measure.map_apply hm he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hp : corrected s g ⁻¹' E =
      ((s ∩ g ⁻¹' E) ×ˢ univ) ∪ (sᶜ ×ˢ E) := by
    ext ⟨z,x⟩
    by_cases hz : z ∈ s <;> simp [corrected,hz]
  have hd : Disjoint ((s ∩ g ⁻¹' E) ×ˢ (univ : Set X)) (sᶜ ×ˢ E) :=
    disjoint_left.mpr fun _ hx hy => hy.1 hx.1.1
  rw [← measureReal_def,hp,measureReal_union hd (hs.compl.prod he),
    measureReal_prod_prod,measureReal_prod_prod,h E he,measureReal_compl hs,
    measureReal_univ_eq_one,measureReal_univ_eq_one,← measureReal_def]
  ring

variable {J K : Type} [Fintype J] [Fintype K] {M : Measure X} {t : ℝ≥0}
    {V : Row J → ℝ} {s : Set (Row J)} {b : Set (Row K)} {g : Row J → X}

namespace Overlap
variable (h : Overlap M t V s b g)
include h

theorem decode (hm : Bounded V) (hp : 0 < M.real univ) (E : Set X) (he : MeasurableSet E) :
    (tilt (law J t) V 1).real (s ∩ g ⁻¹' E) =
      (tilt (law J t) V 1).real s * (cond M univ).real E := by
  apply mul_left_cancel₀ (hm.Z_pos (law J t) 1).ne'
  rw [← h.event hm E he,← mul_assoc,← h.total hm]
  have hν : (cond M univ).real E = (M.real univ)⁻¹ * M.real E := by
    rw [measureReal_def,cond_apply MeasurableSet.univ,univ_inter,
      ENNReal.toReal_mul,ENNReal.toReal_inv]
    rfl
  rw [hν]
  field_simp
  ring

theorem sample (hm : Bounded V) (hp : 0 < M.real univ)
    {F : Row J → Row J} (hf : MeasurePreserving F (normals J) (tilt (law J t) V 1)) :
    MeasurePreserving (corrected (F ⁻¹' s) (g ∘ F))
      ((normals J).prod (cond M univ)) (cond M univ) := by
  have h₀ := ENNReal.toReal_pos_iff.mp hp
  letI : IsFiniteMeasure M := ⟨h₀.2⟩
  letI := cond_isProbabilityMeasure h₀.1.ne'
  apply corrected_law (hf.measurable h.image) (h.read.comp hf.measurable)
  intro E he
  rw [Set.preimage_comp,← Set.preimage_inter,hf.measureReal_preimage
    (h.image.inter (h.read he)).nullMeasurableSet,hf.measureReal_preimage h.image.nullMeasurableSet]
  exact h.decode hm hp E he

end Overlap
end KS.Shell
