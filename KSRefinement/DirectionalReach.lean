import KSRefinement.DensityReach
import KSRefinement.ConstraintRange

/-!
# A distant argument removes all short loops

A coordinate projection kills any specified slot of a multilinear
derivative. The argument works at every finite derivative order,
including repeated slots.
-/
noncomputable section
namespace KS.Flat
open Smooth Axial Cover Block Finset Real Trial Grid
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def eraseDir (i : I) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.proj i).smulRight (unit i)

omit [Fintype I] in
theorem eraseDir_apply (i : I) (x : I → ℝ) : eraseDir i x = x - x i • unit i := rfl

omit [Fintype I] in
theorem eraseDir_unit (i : I) : eraseDir i (unit i) = 0 := by
  rw [eraseDir_apply]
  simp [unit]

theorem iterated_slot_zero {f : (I → ℝ) → ℝ} (hf : ContDiff ℝ n f) (i : I)
    (he : ∀ x, f (eraseDir i x) = f x) (x : I → ℝ) (m : Fin n → (I → ℝ))
    (a : Fin n) (ha : m a = unit i) : iteratedFDeriv ℝ n f x m = 0 := by
  have hh : f ∘ eraseDir i = f := funext he
  conv_lhs => rw [← hh,(eraseDir i).iteratedFDeriv_comp_right hf x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ContinuousMultilinearMap.map_coord_zero _ a (ha.symm ▸ eraseDir_unit i)

theorem iterated_slot_eq {f g : (I → ℝ) → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (i : I) (he : ∀ x, f (eraseDir i x) - g (eraseDir i x) = f x - g x)
    (x : I → ℝ) (m : Fin n → (I → ℝ)) (a : Fin n) (ha : m a = unit i) :
    iteratedFDeriv ℝ n f x m = iteratedFDeriv ℝ n g x m := by
  have ht := iterated_slot_zero (hf.sub hg) i he x m a ha
  have hv : f = fun y => (f y - g y) + g y := funext fun _ => (sub_add_cancel _ _).symm
  conv_lhs => rw [hv,iteratedFDeriv_add_apply' (hf.sub hg).contDiffAt hg.contDiffAt,
    ContinuousMultilinearMap.add_apply,ht,zero_add]

variable {N T k : ℕ} [NeZero N] [NeZero T]

theorem clipped_erase (B : Links) (i : Source N T k) (x : Source N T k → ℝ) (e : Edge)
    (he : project (N*2^k) (T*2^k) e.1 ≠ i.1.val.1) :
    clipped N T k B (eraseDir i x) e = clipped N T k B x e := by
  have hz : localColor N T k e (unit i) = 0 := array_unit_zero _ _ he
  have hy : array (eraseDir i x) e = array x e := by
    change localColor N T k e (eraseDir i x) = localColor N T k e x
    rw [eraseDir_apply,map_sub,map_smul,hz,smul_zero,sub_zero]
  rw [clipped,hy,clipped]

theorem cell_dist {s : ℕ} (hs : 0 < s) (x y : Site) : size (cell s x - cell s y) ≤ size (x-y) := by
  apply Finset.sup_le_iff.mpr
  intro i _
  have hn : 0 < (s:ℤ) := by exact_mod_cast hs
  have hh := Cover.coord_le (x-y) i
  have hm : (size (x-y):ℤ) ≤ (size (x-y):ℤ) * s :=
    le_mul_of_one_le_right (by positivity) (by omega)
  simp only [Pi.sub_apply] at hh
  have hu := Int.ediv_le_ediv hn (show x i ≤ y i + (size (x-y):ℤ) * s by omega)
  have hl := Int.ediv_le_ediv hn (show y i + (-(size (x-y):ℤ)) * s ≤ x i by
    rw [neg_mul]; omega)
  rw [Int.add_mul_ediv_right _ _ hn.ne'] at hu hl
  simp only [Pi.sub_apply,cell]
  omega

def rootPos (N T k : ℕ) (z : Point (N*2^k) (T*2^k)) : Center N T :=
  position (project N T (cell (2^k) (site z)))

theorem erase_reach (B : Links) (i : Source N T k) (x : Source N T k → ℝ)
    (z : Point (N*2^k) (T*2^k)) (e : Edge)
    (he : (size (e.1 - site z):ℝ) < dist (finePos N T k i) (rootPos N T k z)) :
    clipped N T k B (eraseDir i x) e = clipped N T k B x e := by
  apply clipped_erase
  intro h
  rw [fine_center h,rootPos] at he
  exact (not_le.mpr he) ((dist_project N T _ _).trans (Nat.cast_le.mpr (cell_dist (by positivity) _ _)))

end KS.Flat
