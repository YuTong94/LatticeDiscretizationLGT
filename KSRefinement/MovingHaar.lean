import KSRefinement.RegularPatch

/-!
# Evaluation of the Haar pushforward at the current reference field

The positive field-independent denominator comes from the output
chart at zero. The derivative in the source chart is taken with the
reference held fixed throughout.
-/
noncomputable section
namespace KS.Cube
open Wilson MeasureTheory Set Metric Decay
open scoped ENNReal NNReal Matrix Classical

variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [PseudoMetricSpace Z]
  {p : I × Fin 3 → Z}
  {Q : (I → SU2) → J → SU2} {A : I → SU2} {B : J → SU2}
  {H : Set (I → SU2)} {O E : Set (J → SU2)} {V : (I → SU2) → ℝ}
  {f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ}
  {L : Matrix (J × Fin 3) (I × Fin 3) ℝ}
  {d e r g η : ℝ} {t : ℝ≥0}

theorem RegularPatch.density (h : RegularPatch Q A B H O f d e)
    (hc : Continuous V) (hv : ∀ u, 0 ≤ V u) (hs : ∀ u, u ∉ H → V u = 0)
    (hl : LevelChart p L (normal L) f r η) (hd : d ≤ r)
    (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (ht : t ≠ 0) :
    PatchDensity (pushLaw Q V) (RP.Cut.law J) O
      (ratioDensity e B (sliceValue L f r d t (inputTest A d V))) := by
  have hi := input_test h.source A hc hv
  refine h.target.transfer h.domain h.near (hl.slice_continuous h.source.pos hd hi t) ?_
  intro E hm he
  have hφ : Measurable (outputTest B e E) :=
    ((measurable_const.indicator hm).comp (linksAt_continuous B).measurable).indicator
      measurableSet_ball
  rw [h.source_integral hc hs hm he,hl.log_pushforward h.source.pos hd hi hG hg ht hφ,
    ← lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ ball (0 : J × Fin 3 → ℝ) e
  · rw [outputTest,indicator_of_mem ha,indicator_of_mem ha]
  rw [outputTest,indicator_of_not_mem ha,indicator_of_not_mem ha,mul_zero]

def centerValue (A : I → SU2) (L : Matrix (J × Fin 3) (I × Fin 3) ℝ)
    (f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ) (r d e : ℝ) (t : ℝ≥0)
    (V : (I → SU2) → ℝ) :=
  ENNReal.ofReal (sliceValue L f r d t (inputTest A d V) 0 / linkScale e ^ Fintype.card J)

/-- The only geometric information required at a center is a patch,
a right inverse with the stated derivative estimates, and a Gram gap. -/
theorem moving_density {S : Set (J → SU2)} (ho : IsOpen S)
    (hc : Continuous V) (hv : ∀ u, 0 ≤ V u) (hs : ∀ u, u ∉ H → V u = 0)
    (ht : t ≠ 0) {W : (J → SU2) → ℝ≥0∞}
    (hp : ∀ B ∈ S, ∃ O A f L d e r η g,
      RegularPatch Q A B H O f d e ∧ LevelChart p L (normal L) f r η ∧
      d ≤ r ∧ Gap g (L*Lᵀ) ∧ 0 < g ∧ W B = centerValue A L f r d e t V) :
    PatchDensity (pushLaw Q V) (RP.Cut.law J) S W := by
  letI := probability_haar (RP.Cut.law J)
  apply PatchDensity.glue ho
  intro B hb
  obtain ⟨O,A,f,L,d,e,r,η,g,h,hl,hd,hG,hg,he⟩ := hp B hb
  exact ⟨O,_,h.center,h.density hc hv hs hl hd hG hg ht,he.trans (ratioDensity_self ..).symm⟩

end KS.Cube
