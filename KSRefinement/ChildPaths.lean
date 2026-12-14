import KSRefinement.CoverFilling
import Mathlib.Data.Int.DivMod

/-!
# Nested child roots

An ordered list of child offsets is exactly one offset at the product
scale. Integer division handles sites on either side of the root.
-/

noncomputable section
namespace KS.Cover

variable {s d : ℕ}

def box : (d : ℕ) → (Fin d → Child s) → Child (s^d)
  | 0, _ => fun _ => ⟨0, by simp⟩
  | d+1, w => fun i => finCongr (pow_succ' s d).symm
      (finProdFinEquiv (w 0 i, box d (Fin.tail w) i))

theorem box_cons (w : Fin d → Child s) (c : Child s) (i : Fin 3) :
    (box (d+1) (Fin.cons c w) i).val =
      (box d w i).val + s^d * (c i).val := by
  rw [box,Fin.tail_cons]
  exact finProdFinEquiv_apply_val (c i,box d w i)

theorem box_injective (s d : ℕ) : Function.Injective (box (s := s) d) := by
  induction d with
  | zero =>
    intro v w _
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    intro v w h
    have hh (i : Fin 3) : (v 0 i,box d (Fin.tail v) i) = (w 0 i,box d (Fin.tail w) i) := by
      apply finProdFinEquiv.injective
      apply (finCongr (pow_succ' s d).symm).injective
      exact congrFun h i
    have h₁ : v 0 = w 0 := funext fun i => congrArg Prod.fst (hh i)
    have h₂ : Fin.tail v = Fin.tail w := ih (funext fun i => congrArg Prod.snd (hh i))
    exact (Fin.cons_self_tail v).symm.trans (by rw [h₁,h₂,Fin.cons_self_tail])

theorem child_card (s : ℕ) : Fintype.card (Child s) = s^3 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem box_bijective (s d : ℕ) : Function.Bijective (box (s := s) d) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨box_injective _ _,?_⟩
  rw [Fintype.card_fun,child_card,child_card,Fintype.card_fin,← pow_mul,← pow_mul,
    Nat.mul_comm]

theorem ancestor_cons (hs : 0 < s) (w : Fin d → Child s) (c : Child s) (x : Site) :
    ancestor (box (d+1) (Fin.cons c w)) x = ancestor c (ancestor (box d w) x) := by
  funext i
  have hn : (s:ℤ)^d ≠ 0 := by positivity
  simp only [ancestor,anchor,box_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  rw [← add_assoc, mul_comm ((s:ℤ)^d),pow_succ,← Int.ediv_ediv_eq_ediv_mul _ (by positivity),
    Int.add_mul_ediv_right _ _ hn]

end KS.Cover
