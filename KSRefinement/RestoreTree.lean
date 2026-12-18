import KSRefinement.TreeHaar

/-!
# Recovering the full Haar integral from independent tree and free links

Restore the tree draw and undo its gauge on every other link. This
also applies to integrands without a gauge invariance hypothesis.
-/
noncomputable section
namespace KS.Cube
open Grid Torus HaarSplit MeasureTheory Wilson
open scoped Classical

set_option synthInstance.maxSize 1024

abbrev Branch (N T s : ℕ) := {e : Bond N T // isTree s e}
abbrev TreeLinks (N T s : ℕ) := Branch N T s → SU2

variable {N T s : ℕ}

def restore (p : TreeLinks N T s × FreeLinks N T s) : SpaceTime N T :=
  (chart N T).pack (update (isTree s) (leftFrame s)⁻¹ (rightFrame s)⁻¹
    (combine (isTree s) p))

theorem cont_restore (N T s : ℕ) : Continuous (restore (N := N) (T := T) (s := s)) :=
  (chart N T).cont_back.comp ((cont_update (isTree s) (leftFrame_cont s N T).inv
    (rightFrame_cont s N T).inv).comp (cont_combine (isTree s)))

theorem restore_branch (p : TreeLinks N T s × FreeLinks N T s) (e : Branch N T s) :
    (chart N T).read (restore p) e.val = p.1 e := by
  simp only [restore,(chart N T).read_pack,update,mix,ite_eq_left e.2,combine,dite_eq_left e.2]

variable [NeZero N] [NeZero T]

theorem restore_free (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    (p : TreeLinks N T s × FreeLinks N T s) : takeFree s (restore p) = p.2 := by
  rw [free_update hs hn ht,Function.comp_apply,Function.comp_apply,restore,
    (chart N T).read_pack,undo _ (frame_dep hs hn ht),free_combine]

theorem restore_fixed (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    (p : TreeLinks N T s × FreeLinks N T s) : gridFix s (restore p) = insertFree p.2 := by
  rw [← reinsert hs hn ht,restore_free hs hn ht]

theorem restore_haar (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) :
    MeasurePreserving restore ((RP.Cut.law (Branch N T s)).prod (RP.Cut.law (Free N T s)))
      (productHaar N T) := by
  let := product_left N T
  have hp := update_preserves (isTree s) (leftFrame_cont s N T).inv (rightFrame_cont s N T).inv
    (by
      intro X Y he
      obtain ⟨ha,hb⟩ := frame_dep hs hn ht X Y he
      exact ⟨congrArg Inv.inv ha,congrArg Inv.inv hb⟩)
  exact ((chart N T).pack_preserves (productHaar N T)).comp
    (hp.comp (combine_preserves (isTree s)))

end KS.Cube
