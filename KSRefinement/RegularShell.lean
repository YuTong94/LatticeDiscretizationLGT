import KSRefinement.ShellCoefficients
import KSRefinement.ShellRestriction

/-!
# Fifth-order comparison on the regular shell

The small variance threshold and the prefactor precede both coordinate
counts. The coefficients precede the choice of the restricted integral
and of its variance. The same coefficients apply to every domain with
the stated overlap and inclusions.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Real Set
open scoped NNReal

def FifthBound (c D A τ : ℝ) :=
    ∀ (J : Type) [Fintype J] [DecidableEq J] (v : ℕ → Row J → ℝ),
      Perturbation v 5 9 (Fintype.card J * D) D →
      (∀ j, |loopCoeffs v j| ≤ A * Fintype.card J) ∧
      ∀ (t : ℝ≥0), t ≠ 0 → (t:ℝ) ≤ τ →
      ∀ (X K : Type) [MeasurableSpace X] [Fintype K] (M : Measure X)
        (s : Set (Row J)) (b : Set (Row K)) (g : Row J → X),
      Overlap M t (potential v 5 t) s b g →
      box J (radius c t) ⊆ s → box K c ⊆ b →
      0 < M.real univ ∧
      |(-log (M.real univ)) - ∑ j ∈ Finset.range 5, (t:ℝ)^j * loopCoeffs v j| ≤
        A * max (Fintype.card J : ℝ) (Fintype.card K : ℝ) * (t:ℝ)^5

attribute [local irreducible] tailCost
theorem canonical_fifth_order {c D : ℝ} (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ A τ : ℝ, 0 < A ∧ 0 < τ ∧ τ ≤ 1 ∧ FifthBound c D A τ := by
  obtain ⟨B,hB,h⟩ := fifth_order D
  have hl : 0 ≤ (5:ℕ)*D := mul_nonneg (Nat.cast_nonneg _) hd
  obtain ⟨τ,hτ,hτ',hsmall⟩ := small_variance hc hl
  have hp := tailCost_pos hc 5
  refine ⟨2*tailCost c 5+B,τ,by positivity,hτ,hτ',fun J _ _ v hv => ?_⟩
  obtain ⟨ha,he⟩ := Expansion.intrinsic (k := 4) (h J v hv)
  refine ⟨fun j => (ha j).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)),
    fun t ht ht' X K _ _ M s b g ho hi hj => ?_⟩
  have htp : 0 < (t:ℝ) := by exact_mod_cast (pos_of_ne_zero ht)
  have h1 := ht'.trans hτ'
  obtain ⟨hs,hx⟩ := hsmall t htp ht'
  obtain ⟨hr,hq⟩ := radius_bound htp h1 hc hs
  have hz : 0 ≤ cutoff c t := by unfold cutoff; positivity
  obtain ⟨hm,hv',hd'⟩ := hv.admissible.smooth t ht h1
  refine ⟨(ho.masses hm hv' hd' hl ht hz hx hr hq hi hj).2.2,?_⟩
  have hg := ho.log_error hm hv' hd' hl ht hz hx hr hq hi hj
  let N := max (Fintype.card J:ℝ) (Fintype.card K:ℝ)
  have hn : 0 ≤ N := (Nat.cast_nonneg _).trans (le_max_left ..)
  refine (abs_sub_le _ (freeEnergy (potential v 5) t) _).trans ?_
  rw [add_mul,add_mul]
  refine add_le_add (hg.trans ?_) ((he t ht h1).trans ?_)
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exit_order hc htp 5) zero_le_two) hn).trans_eq ?_
    dsimp [N]
    ring
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left ..) hB.le) (by positivity)

theorem regular_fifth_order {c D : ℝ} (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ A τ : ℝ, 0 < A ∧ 0 < τ ∧ τ ≤ 1 ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J] (v : ℕ → Row J → ℝ),
      Perturbation v 5 9 (Fintype.card J * D) D →
      ∃ a : ℕ → ℝ, (∀ j, |a j| ≤ A * Fintype.card J) ∧
      ∀ (t : ℝ≥0), t ≠ 0 → (t:ℝ) ≤ τ →
      ∀ (X K : Type) [MeasurableSpace X] [Fintype K] (M : Measure X)
        (s : Set (Row J)) (b : Set (Row K)) (g : Row J → X),
      Overlap M t (potential v 5 t) s b g →
      box J (radius c t) ⊆ s → box K c ⊆ b →
      0 < M.real univ ∧
      |(-log (M.real univ)) - ∑ j ∈ Finset.range 5, (t:ℝ)^j * a j| ≤
        A * max (Fintype.card J : ℝ) (Fintype.card K : ℝ) * (t:ℝ)^5 := by
  obtain ⟨A,τ,ha,ht,hu,h⟩ := canonical_fifth_order hc hd
  exact ⟨A,τ,ha,ht,hu,fun J _ _ v hv => ⟨loopCoeffs v,h J v hv⟩⟩

end KS.Shell
