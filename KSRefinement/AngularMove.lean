import KSRefinement.AngularPotential

/-!
# Translation of the periodic Gaussian lift

Translation of the input induces an exact translation by whole cells
on the output cochain and its scalar gauge correction.
-/
noncomputable section
namespace KS.Flat
open Cover Stencil Cube
open scoped Classical
open Grid

variable {N T M s k : ℕ} {c : ℝ} {A B : Cochain}

theorem angular_move (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : Slab.boundedField A) (z : Site) :
    Block.angular M s c (move z A) = move (s • z) (Block.angular M s c A) := by
  have hz : Slab.boundedField (move z A) := by
    obtain ⟨K,hK,h⟩ := ha
    exact ⟨K,hK,fun b => h (shift z b)⟩
  funext e
  have h := (shift z).hasSum_iff.mpr (Block.angular_sum hc hM hs ha (shift (s • z) e))
  apply HasSum.unique (Block.angular_sum hc hM hs hz e)
  refine h.congr_fun fun b => ?_
  simp only [Function.comp_apply,Block.covariant hM hs c z e b]
  rfl

theorem restore_move (k : ℕ) (A B : Cochain) (z : Site) :
    restore k (move z A) (move ((2^k:ℕ) • z) B) =
      move ((2^k:ℕ) • z) (restore k A B) := by
  have hs : 0 < (2:ℕ)^k := by positivity
  rw [restore,restore,raw_group_shift,← fix_shift hs]
  rw [show move z A - move z (raw^[k] B) = move z (A - raw^[k] B) from rfl,
    copy_shift hs]
  rfl

theorem liftPotential_period (h : Periodic (N*2^k) (T*2^k) B) {x y : Site}
    (he : project (N*2^k) (T*2^k) x = project (N*2^k) (T*2^k) y) :
    liftPotential k B x = liftPotential k B y := by
  obtain ⟨ha,ho⟩ := Cube.split (by positivity : 0 < (2:ℕ)^k) he
  have hx : (2^k:ℕ) • (cell (2^k) x - cell (2^k) y) + y = x := by
    rw [smul_sub,← Cube.origin,← Cube.origin,sub_add_eq_add_sub,add_sub_assoc,
      Cube.residue,← ho,Cube.origin_add]
  have hv : project N T (cell (2^k) x - cell (2^k) y) = 0 := by
    rw [project_sub,ha,sub_self]
  have hd := liftPotential_shift k (cell (2^k) x - cell (2^k) y) B y
  rw [h.move_eq (project_smul hv _),hx] at hd
  exact hd.symm

end KS.Flat
