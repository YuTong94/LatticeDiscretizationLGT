import KSRefinement.Euclidean

/-!
# Haar probability in the defining matrix representation
-/
noncomputable section
namespace KS.Paper
open Wilson MeasureTheory TopologicalSpace

abbrev MatrixGroup := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)

scoped instance : MeasurableSpace MatrixGroup := borel MatrixGroup
scoped instance : BorelSpace MatrixGroup := ⟨rfl⟩

private theorem continuous_pair {X : Type} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => (⟨a x, b x⟩ : ℂ)) := by
  have e : (fun x => (⟨a x,b x⟩ : ℂ)) = fun x => (a x : ℂ) + b x * Complex.I := by
    funext x
    exact (Complex.re_add_im (⟨a x,b x⟩ : ℂ)).symm
  rw [e]
  exact (Complex.continuous_ofReal.comp ha).add
    ((Complex.continuous_ofReal.comp hb).mul continuous_const)

theorem continuous_fundamental : Continuous fundamental := by
  apply continuous_matrix
  intro i j
  have hc : Continuous (fun q : SU2 => q.val) := continuous_subtypeVal
  have hr := Quaternion.continuous_re.comp hc
  have hi := Quaternion.continuous_imI.comp hc
  have hj := Quaternion.continuous_imJ.comp hc
  have hk := Quaternion.continuous_imK.comp hc
  fin_cases i <;> fin_cases j
  · exact continuous_pair hr hi
  · exact continuous_pair hj hk
  · exact continuous_pair hj.neg hk
  · exact continuous_pair hr hi.neg

theorem fundamental_continuous : Continuous fundamentalEquiv :=
  continuous_fundamental.subtype_mk _

def fundamentalHomeomorph : SU2 ≃ₜ MatrixGroup :=
  Continuous.homeoOfEquivCompactToT2 (f := fundamentalEquiv.toEquiv) fundamental_continuous

theorem fundamental_inverse : Continuous fundamentalEquiv.symm :=
  fundamentalHomeomorph.symm.continuous

private theorem image_invariant {G H : Type} [Mul G] [Mul H] [TopologicalSpace G]
    [TopologicalSpace H] [ContinuousMul G] [ContinuousMul H] [MeasurableSpace G]
    [MeasurableSpace H] [BorelSpace G] [BorelSpace H] (e : G ≃* H)
    (he : Continuous e) (μ : Measure G) [μ.IsMulLeftInvariant] :
    (μ.map e).IsMulLeftInvariant := by
  constructor
  intro h
  obtain ⟨g,rfl⟩ := e.surjective h
  rw [Measure.map_map (continuous_const_mul _).measurable he.measurable]
  have heq : (e g * ·) ∘ e = e ∘ (g * ·) := by
    funext x
    exact (map_mul e g x).symm
  rw [heq, ← Measure.map_map he.measurable (continuous_const_mul g).measurable,
    map_mul_left_eq_self]

theorem matrix_probability : IsProbabilityMeasure (linkHaar.map fundamentalEquiv) :=
  (Measure.isProbabilityMeasure_map_iff fundamental_continuous.measurable.aemeasurable).2 inferInstance

theorem matrix_invariant : (linkHaar.map fundamentalEquiv).IsMulLeftInvariant :=
  image_invariant fundamentalEquiv fundamental_continuous linkHaar

/-- No change of Haar normalization occurs in passing to the defining representation. -/
theorem matrix_haar (μ : Measure MatrixGroup) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] : linkHaar.map fundamentalEquiv = μ := by
  let ν := μ.map fundamentalEquiv.symm
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff fundamental_inverse.measurable.aemeasurable).2 inferInstance
  let : ν.IsMulLeftInvariant := image_invariant fundamentalEquiv.symm fundamental_inverse μ
  let K : PositiveCompacts SU2 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have hh (m : Measure SU2) [IsProbabilityMeasure m] [m.IsMulLeftInvariant] :
      m = Measure.haarMeasure K := by
    have h := Measure.haarMeasure_unique m K
    rw [show (K : Set SU2) = Set.univ from rfl, measure_univ, one_smul] at h
    exact h
  rw [(hh linkHaar).trans (hh ν).symm]
  change (μ.map fundamentalEquiv.symm).map fundamentalEquiv = μ
  rw [Measure.map_map fundamental_continuous.measurable fundamental_inverse.measurable]
  simp

end KS.Paper
