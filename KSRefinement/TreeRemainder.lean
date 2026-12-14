import KSRefinement.WordRemainder

/-!
# Logarithm of a closed tree path and the linear circulation

The estimates use signed unwrapped segments. The hypothesis on
link distances is confined to the box traversed by the two paths.
-/

noncomputable section
namespace KS.Axial
open Wilson Cover

variable {V : Links} {L : ℝ} {r : ℕ} {z x : Site}

theorem LinearWord.walk (i : Fin 3) (a : ℤ) (f : ℤ → SU2)
    (h : ∀ j ∈ Cover.segment a, gap (f j) ≤ L) :
    LinearWord i (Axial.walk a f) (line a (fun j => component i (f j))) (a.natAbs * L) := by
  revert h
  refine Int.inductionOn' a 0 ?_ ?_ ?_
  · intro _
    simpa only [walk_zero,line_zero,Int.natAbs_zero,Nat.cast_zero,zero_mul] using one i
  · intro j hj ih h
    have hg := ih (fun k hk => h k (by
      simp only [Cover.segment,Finset.mem_Ico] at hk ⊢
      omega))
    have ht := letter i (h j (by simp only [Cover.segment,Finset.mem_Ico]; omega))
    rw [walk_succ,line_succ,show (j+1).natAbs = j.natAbs+1 by omega,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact hg.mul ht
  intro j hj ih h
  have hg := ih (fun k hk => h k (by
    simp only [Cover.segment,Finset.mem_Ico] at hk ⊢
    omega))
  have ht := letter i (h (j-1) (by simp only [Cover.segment,Finset.mem_Ico]; omega))
  have hline (g : ℤ → ℝ) : line (j-1) g = line j g + -g (j-1) := by
    have he := line_succ (j-1) g
    rw [sub_add_cancel] at he
    rw [he,add_neg_cancel_right]
  rw [walk_pred,hline,show (j-1).natAbs = j.natAbs+1 by omega,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact hg.mul ht.inv

def logs (V : Links) (i : Fin 3) : Field := fun b => component i (V b)

def NearLinks (V : Links) (z : Site) (r : ℕ) (L : ℝ) :=
  ∀ y : Site, size y ≤ r → ∀ i, gap (V (z+y,i)) ≤ L

theorem NearLinks.path (h : NearLinks V z r L) (hL : 0 ≤ L) (i : Fin 3)
    (hx : size x ≤ r) :
    LinearWord i (Axial.path z V x) (Cover.path (logs V i ∘ shift z) x) (3*r*L) := by
  have hr (j) := (coord_le x j).trans hx
  have a := LinearWord.walk i (x 0) (fun t => V (z+point t 0 0,0))
    (fun t ht => h _ (point_le ((segment_abs ht).trans (hr 0)) (Nat.zero_le _) (Nat.zero_le _)) _)
  have b := LinearWord.walk i (x 1) (fun t => V (z+point (x 0) t 0,1))
    (fun t ht => h _ (point_le (hr 0) ((segment_abs ht).trans (hr 1)) (Nat.zero_le _)) _)
  have d := LinearWord.walk i (x 2) (fun t => V (z+point (x 0) (x 1) t,2))
    (fun t ht => h _ (point_le (hr 0) (hr 1) ((segment_abs ht).trans (hr 2))) _)
  refine ((a.mul b).mul d).mono ?_
  have he (j) := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hr j)) hL
  linarith only [he 0,he 1,he 2]

theorem NearLinks.tree (h : NearLinks V z r L) (hL : 0 ≤ L) (i : Fin 3)
    {e : Edge} (he : edgeRadius e + 1 ≤ r) :
    LinearWord i (loop z V e) (Cover.tree (logs V i ∘ shift z) e) ((6*r+1)*L) := by
  have hx : size e.1 ≤ r := (Nat.le_succ _).trans he
  have hy := (step_size e.1 e.2).trans he
  have hu : gap (V (shift z e)) ≤ L := h _ hx _
  rw [tree_apply,sub_eq_add_neg]
  exact (((h.path hL i hx).mul (LinearWord.letter i hu)).mul (h.path hL i hy).inv).mono
    (by linarith)

theorem NearLinks.error (h : NearLinks V z r L) (hL : 0 ≤ L) (i : Fin 3)
    {e : Edge} (he : edgeRadius e + 1 ≤ r) :
    |Cover.tree (logs V i ∘ shift z) e - SlabTime.coordinates z V i e| ≤
      4 * logCost * ((6*r+1)*L)^2 :=
  (h.tree hL i he).log_bound

end KS.Axial
