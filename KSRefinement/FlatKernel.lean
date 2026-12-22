import KSRefinement.FlatCovariance
import KSRefinement.FlatFilling

/-!
# A translation formula for a zero-block variation

At a fixed offset from any anchor, each tree-fixed variation in the
kernel is the same finite functional of the plaquettes translated to
that anchor. The origin of the global strips moves with the anchor.
-/
noncomputable section
namespace KS.Flat
open Cover Cube Stencil

variable {s : ℕ} {A : Cochain}

theorem line_vanish {z : ℤ} (hz : 0 ≤ z) (f : ℤ → ℝ)
    (h : ∀ i ∈ segment z, f i = 0) : line z f = 0 := by
  rw [line,ite_eq_left hz]
  exact Finset.sum_eq_zero h

theorem potential_zero (hs : 0 < s) (h : OnSlice s A) (x : Site) : potential s A x = 0 := by
  have ha := off_range hs x 0
  have hb := off_range hs x 1
  have hc := off_range hs x 2
  have hz : 0 ≤ (0:ℤ) ∧ (0:ℤ) < s := ⟨le_rfl,by omega⟩
  simp only [potential,origin,transport,path,move_apply]
  suffices ∀ u v w : ℝ, u = 0 → v = 0 → w = 0 → u + v + w = 0 by
    apply this
    · apply line_vanish ha.1
      intro i hi
      obtain ⟨hp,hl⟩ := segment_lt ha hi
      apply h
      simp only [Cube.Tree,crosses,point_inside _ hp hz hz]
      exact ⟨ne_of_lt hl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
    · apply line_vanish hb.1
      intro i hi
      obtain ⟨hp,hl⟩ := segment_lt hb hi
      apply h
      simp only [Cube.Tree,crosses,point_inside _ ha hp hz]
      exact ⟨ne_of_lt hl,.inr (.inl ⟨rfl,rfl⟩)⟩
    apply line_vanish hc.1
    intro i hi
    obtain ⟨hp,hl⟩ := segment_lt hc hi
    apply h
    simp only [Cube.Tree,crosses,point_inside _ ha hb hp]
    exact ⟨ne_of_lt hl,.inl rfl⟩
  rintro _ _ _ rfl rfl rfl
  simp

theorem fix_of_slice (hs : 0 < s) (h : OnSlice s A) : fix s A = A := by
  funext e
  simp only [fix,Pi.sub_apply,grad,potential_zero hs h,sub_zero]

theorem copy_shift (hs : 0 < s) (z : Site) (A : Cochain) :
    copy s (move z A) = move (s • z) (copy s A) := by
  funext e
  rcases e with ⟨x,i⟩
  rw [move_apply]
  simp only [copy,crosses,offset_add,cell_add hs,move_apply]
  congr 1

theorem error_shift (k : ℕ) (z : Site) (A : Cochain) :
    error k (move ((2^k:ℕ) • z) A) = move ((2^k:ℕ) • z) (error k A) := by
  rw [error,fix_shift (by positivity),raw_group_shift,copy_shift (by positivity)]
  rfl

def moveFace (z : Site) (C : Curvature) : Curvature := fun f => C (z+f.1,f.2)

theorem curl_move (z : Site) (A : Cochain) : curl (move z A) = moveFace z (curl A) := by
  funext f
  simp only [moveFace,curl,move_apply,shift_step]

theorem filling_shift (k : ℕ) (z : Site) (A : Cochain) :
    filling k (moveFace ((2^k:ℕ) • z) (curl A)) = move ((2^k:ℕ) • z) (error k A) := by
  rw [← curl_move,fill_curl,error_shift]

theorem zero_block {k : ℕ} (h : OnSlice (2^k) A) (hb : raw^[k] A = 0) (z : Site) :
    filling k (moveFace ((2^k:ℕ) • z) (curl A)) = move ((2^k:ℕ) • z) A := by
  have he : copy (2^k) 0 = 0 := map_zero (copy_rows _).linear
  rw [filling_shift,error,fix_of_slice (by positivity) h,hb,he,sub_zero]

end KS.Flat
