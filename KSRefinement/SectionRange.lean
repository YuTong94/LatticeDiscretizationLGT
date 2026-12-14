import KSRefinement.ConstraintRange

/-!
# A finite range for the transported section

The range is obtained from the finitely many scalar formulas on
one cube. No choice of a radius depending on the periods is made.
-/
noncomputable section
namespace KS.Flat
open Cover Axial Cube Decay Finset
open Grid (site project)
open scoped Classical Matrix

theorem section_radius (k : ℕ) :
    ∃ D : ℕ, ∀ x : Site, ∀ i : Fin 3, ∀ A : Cochain,
      (∀ e : Edge, size (e.1-cell (2^k) x) ≤ D → A e = 0) → sectionMap k A (x,i) = 0 := by
  let s := (2:ℕ)^k
  choose U h using fun p : Residue s × Fin 3 => (section_rows k (toSite p.1,p.2)).finite
  let S := univ.biUnion U
  refine ⟨S.sup (fun e => size e.1),?_⟩
  intro x i A ha
  let z := cell s x
  obtain ⟨a,he⟩ := as_residue (show 0 < s by unfold s; positivity) x
  have hz : sectionMap k (move z A) (toSite a,i) = sectionMap k 0 (toSite a,i) := by
    apply h (a,i)
    rintro ⟨y,j⟩ hy
    rw [move_apply]
    apply ha
    change size (z+y-z) ≤ _
    rw [add_sub_cancel_left]
    exact le_sup (f := fun e : Edge => size e.1)
      (mem_biUnion.mpr ⟨(a,i),mem_univ _,hy⟩)
  have h0 : sectionMap k 0 = 0 := map_zero (section_rows k).linear
  rw [h0,section_shift,move_apply,he,show (2^k:ℕ) • z + offset s x = x from origin_add s x] at hz
  exact hz

theorem push_band (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B,
      Band (finePos N T k) (coarsePos N T) D (pushMatrix N T k B) := by
  obtain ⟨D,h⟩ := section_radius k
  refine ⟨D,Nat.cast_nonneg _,?_⟩
  intro N T _ _ B i j hij
  let x := site i.1.val.1
  let z := cell (2^k) x
  by_contra! hfar
  apply hij
  change sectionMap k (fun a => gather z B (feed (unit j)) a i.2) (x,i.1.val.2) = 0
  apply h
  intro e he
  have hp : project N T e.1 ≠ j.1.1 := by
    intro he'
    change (D:ℝ) < dist (position (project N T z)) (position j.1.1) at hfar
    rw [← he',dist_comm] at hfar
    exact (not_le.mpr hfar) ((dist_project N T _ _).trans (Nat.cast_le.mpr he))
  have hy : feed (unit j) e = 0 := by
    funext b
    rw [feed,unit,Pi.single_eq_of_ne]
    · rfl
    exact fun hh => hp (congrArg (fun a : Target N T => a.1.1) hh)
  rw [gather,hy]
  exact congrFun (map_zero (transportL _)) _

end KS.Flat
