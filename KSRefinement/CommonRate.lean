import KSRefinement.InverseConsequences

/-!
# A common exponent across the preliminary ratios

A fixed dyadic grouping has finitely many possible remainders. Each family
may have its own label type, gap and rate. A member of one family can include
arbitrary side counts, backgrounds, cutoffs and refinement depths.
-/
noncomputable section
namespace KS.Decay
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
  {η V g η' V' g' : ℝ} {H : Matrix X X ℝ}

theorem Controlled.weaken (h : Controlled η V g H) (hv : 0 < V) (hg : 0 < g')
    (he : η' ≤ η) (hV : V ≤ V') (hgap : g' ≤ g) : Controlled η' V' g' H := by
  intro u hu
  obtain ⟨hi,hi',hr⟩ := h u hu
  exact ⟨hi,hi',(hr.restrict he).enlarge (div_le_div₀ (hv.le.trans hV) hV (by positivity) (by linarith))⟩

/-- Only the set of kinds of steps is finite. Each kind can have
infinitely many instances, with changing matrix dimensions. -/
theorem common_rates {I : Type} [Fintype I] [Nonempty I] {F : I → Type*}
    (Y : ∀ i, F i → Type) [∀ i a, Fintype (Y i a)] [∀ i a, DecidableEq (Y i a)]
    [∀ i a, PseudoMetricSpace (Y i a)] (K : ∀ i a, Matrix (Y i a) (Y i a) ℝ)
    (h : ∀ i, ∃ η V g : ℝ, 0 < η ∧ 0 < V ∧ 0 < g ∧
      ∀ a, Controlled η V g (K i a)) :
    ∃ η V g : ℝ, 0 < η ∧ 0 < V ∧ 0 < g ∧
      ∀ i a, Controlled η V g (K i a) := by
  choose e v d h₁ h₂ h₃ hk using h
  obtain ⟨i,_,hi⟩ := exists_min_image univ e univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ v univ_nonempty
  obtain ⟨k,_,hl⟩ := exists_min_image univ d univ_nonempty
  exact ⟨e i,v j,d k,h₁ i,h₂ j,h₃ k,fun l a =>
    (hk l a).weaken (h₂ l) (h₃ k) (hi l (mem_univ _)) (hj l (mem_univ _))
      (hl l (mem_univ _))⟩

end KS.Decay
