import KSRefinement.AnchorBlock

/-!
# Reference forcing in the hard constraint

The straight lift of a coarse edge crosses exactly one cell wall.
In a flat background the reference field therefore blocks back to
the prescribed field exactly, even with nontrivial holonomy.
-/
noncomputable section
namespace KS.Cube
open Axial Cover
open Wilson (SU2)

theorem axial_line (s : ℕ) (z : Site) (U : Links) (i : Fin 3) :
    path z U (s • Pi.single i (1:ℤ)) =
      walk s (fun n => U (z + Pi.single i n,i)) := by
  have he (a : ℤ) : (Pi.single (0:Fin 3) a : Site) = point a 0 0 := by
    funext j
    fin_cases j <;> simp [point,Pi.single_apply]
  have hf (a : ℤ) : (Pi.single (1:Fin 3) a : Site) = point 0 a 0 := by
    funext j
    fin_cases j <;> simp [point,Pi.single_apply]
  have hg (a : ℤ) : (Pi.single (2:Fin 3) a : Site) = point 0 0 a := by
    funext j
    fin_cases j <;> simp [point,Pi.single_apply]
  have hi : s • (Pi.single i (1:ℤ) : Site) = Pi.single i (s:ℤ) := by
    funext j
    by_cases h : j = i
    · subst j; simp [Pi.smul_apply]
    simp [Pi.single_apply,h,Pi.smul_apply]
  rw [hi]
  fin_cases i <;> simp [he,hf,hg,Axial.path_at]

variable {s : ℕ}

theorem on_line (z : Site) (i : Fin 3) {n : ℕ} (hn : n < s) :
    cell s (s • z + Pi.single i (n:ℤ)) = z ∧
    (crosses s (s • z + Pi.single i (n:ℤ)) i ↔ n+1 = s) := by
  have hs : 0 < (s:ℤ) := by omega
  have he (j : Fin 3) :
      cell s (s • z + Pi.single i (n:ℤ)) j = z j ∧
      offset s (s • z + Pi.single i (n:ℤ)) j = (Pi.single i (n:ℤ) : Site) j := by
    apply (Int.ediv_emod_unique hs).mpr
    simp only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
    exact ⟨add_comm ..,by simp only [Pi.single_apply]; split <;> omega⟩
  refine ⟨funext (fun j => (he j).1),?_⟩
  rw [crosses,(he i).2,Pi.single_eq_same]
  omega

theorem straight_ref (hs : 0 < s) (B : Links) (z : Site) (i : Fin 3) :
    path (s • z) (reference s B) (s • Pi.single i (1:ℤ)) = B (z,i) := by
  rw [axial_line]
  let f := fun n : ℤ => reference s B (s • z + Pi.single i n,i)
  have hp (n : ℕ) (hn : n < s) : walk n f = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,walk_succ,ih (by omega),one_mul]
      exact ref_inside _ _ (mt (on_line z i (by omega : n < s)).2.mp (by omega))
  change walk s f = _
  rw [show (s:ℤ) = ((s-1:ℕ):ℤ)+1 by omega,walk_succ,hp _ (by omega),one_mul]
  obtain ⟨hc,hx⟩ := on_line z i (by omega : s-1 < s)
  unfold f
  rw [ref_edge _ _ (hx.mpr (by omega)),hc]

def forcing (k : ℕ) := 16^k * (2 * ((3*2^k:ℕ):ℝ))

theorem ref_error {δ : ℝ} {B : Links} (k : ℕ) (hb : Axial.Regular δ B)
    (hn : 0 ≤ δ) (e : Edge) :
    gap (Binary.raw^[k] (reference (2^k) B) e * (B e)⁻¹) ≤ forcing k * δ := by
  have hs : 0 < (2:ℕ)^k := by positivity
  have hr := ref_regular hs hb hn
  have he := Binary.straight_error k e.1 e.2 (U := reference (2^k) B)
    (fun _ _ => hr _) hn
  rw [straight_ref hs] at he
  rwa [forcing,mul_assoc]

theorem ref_flat {B : Links} (k : ℕ) (hb : Axial.Regular 0 B) :
    Binary.raw^[k] (reference (2^k) B) = B := by
  funext e
  have h := ref_error k hb le_rfl e
  rw [mul_zero,gap_ratio] at h
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _))))

end KS.Cube
