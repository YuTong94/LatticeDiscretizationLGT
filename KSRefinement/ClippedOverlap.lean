import KSRefinement.RegularDraw
import KSRefinement.Comparison

/-!
# Price of clipping the tilt on a shrinking box

On the common box use the probability with the larger normalizing
integral as a submeasure of both decoded laws. This only charges
one lost tail and needs no inclusion of the full overlap in the box.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Reconstruction
open scoped NNReal Classical
variable {X A J K : Type} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype J] [DecidableEq J] [Fintype K] {t : ℝ≥0} {c D d r R ε L H : ℝ}
    {V W : Row J → ℝ} {M : Measure X} {g : Row J → X}
    {s : Set (Row J)} {b : Set (Row K)}

theorem common_tv {Y : Type} [MeasurableSpace Y]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Measure Y} [IsFiniteMeasure P] {f : Y → X} (hf : Measurable f)
    {a : Set Y} (hp : 1-ε ≤ P.real a)
    (h : ∀ e, MeasurableSet e → P.real (a ∩ f ⁻¹' e) ≤ μ.real e ∧
      P.real (a ∩ f ⁻¹' e) ≤ ν.real e) :
    Comparison.tv μ ν ≤ ε := by
  apply Comparison.tv_le
  intro e he
  obtain ⟨h₁,h₂⟩ := h e he
  obtain ⟨h₃,h₄⟩ := h eᶜ he.compl
  rw [measureReal_compl he,probReal_univ,preimage_compl] at h₃ h₄
  have he' : P.real (a ∩ f ⁻¹' e) + P.real (a ∩ (f ⁻¹' e)ᶜ) = P.real a :=
    measureReal_inter_add_sdiff (hf he)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [DecidableEq J] in
theorem Bounded.common_mass (hV : Bounded V) (hW : Bounded W) (t : ℝ≥0)
    (hz : Z (law J t) V 1 ≤ Z (law J t) W 1) {a : Set (Row J)} (ha : MeasurableSet a)
    (he : EqOn V W a) :
    (tilt (law J t) W 1).real a ≤ (tilt (law J t) V 1).real a := by
  apply le_of_mul_le_mul_left _ (hV.Z_pos (law J t) 1)
  apply (mul_le_mul_of_nonneg_right hz measureReal_nonneg).trans_eq
  rw [← hV.set_weight 1 ha,← hW.set_weight 1 ha]
  exact setIntegral_congr_fun ha fun x hx => by rw [weight,weight,he hx]

omit [DecidableEq J] in
theorem Overlap.clip_tv (h : Overlap M t V s b g) (hp : 0 < M.real univ)
    (hV : Bounded V) (hW : Bounded W) {a : Set (Row J)} (ha : MeasurableSet a)
    (hi : a ⊆ s) (he : EqOn V W a)
    (hv : 1-ε ≤ (tilt (law J t) V 1).real a)
    (hw : 1-ε ≤ (tilt (law J t) W 1).real a) :
    Comparison.tv (cond M univ) ((tilt (law J t) W 1).map g) ≤ ε := by
  have h₀ := ENNReal.toReal_pos_iff.mp hp
  let : IsFiniteMeasure M := ⟨h₀.2⟩
  let := cond_isProbabilityMeasure h₀.1.ne'
  let := hV.prob (law J t) 1
  let := hW.prob (law J t) 1
  let : IsProbabilityMeasure ((tilt (law J t) W 1).map g) :=
    (Measure.isProbabilityMeasure_map_iff h.read.aemeasurable).2 inferInstance
  have h₁ (e) (hm : MeasurableSet e) :
      (tilt (law J t) V 1).real (a ∩ g ⁻¹' e) ≤ (cond M univ).real e := by
    apply (measureReal_mono (inter_subset_inter_left _ hi)).trans
    rw [h.decode hV hp e hm]
    exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
  have h₂ (e) (hm : MeasurableSet e) :
      (tilt (law J t) W 1).real (a ∩ g ⁻¹' e) ≤ ((tilt (law J t) W 1).map g).real e := by
    rw [map_measureReal_apply h.read hm]
    exact measureReal_mono inter_subset_right
  rcases le_total (Z (law J t) V 1) (Z (law J t) W 1) with hz|hz
  · refine common_tv h.read hw fun e hm => ⟨?_,h₂ e hm⟩
    exact (hV.common_mass hW t hz (ha.inter (h.read hm)) (he.mono inter_subset_left)).trans
      (h₁ e hm)
  refine common_tv h.read hv fun e hm => ⟨h₁ e hm,?_⟩
  exact (hW.common_mass hV t hz (ha.inter (h.read hm)) (he.symm.mono inter_subset_left)).trans
    (h₂ e hm)

end KS.Shell
