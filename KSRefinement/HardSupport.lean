import KSRefinement.HardDerivatives

/-!
# Finite range of every derivative slot of the hard equation
-/
noncomputable section
namespace KS.Flat
open Axial Cover Cube Decay Smooth Grid
open scoped Matrix Classical

variable {N T k n : ℕ} [NeZero N] [NeZero T] {B : Links} {x : Source N T k → ℝ}

theorem hard_translate_zero (B : Links) (i : Target N T) (j : Source N T k)
    (hfar : 4 < dist (coarsePos N T i) (finePos N T k j)) (x : Source N T k → ℝ) (s : ℝ) :
    hard N T k B (x + s • unit j) i = hard N T k B x i := by
  have hz (a : Edge) (ha : size (a.1 - (2^k:ℕ) • site i.1.1) ≤ 3*(2^k-1)) :
      array (unit j) a = 0 := by
    apply array_unit_zero
    intro he
    have hr := Block.near_iff.mp (Block.cell_near (by positivity : 0 < (2:ℕ)^k)
      ((2^k:ℕ) • site i.1.1) (d := a.1 - (2^k:ℕ) • site i.1.1) (ha.trans (by omega)))
    rw [add_sub_cancel,anchor_cell (by positivity)] at hr
    rw [coarse_center,fine_center he,dist_comm] at hfar
    exact (not_le.mpr hfar) ((dist_project N T _ _).trans (by exact_mod_cast hr))
  let e := (site i.1.1,i.1.2)
  have he : Binary.raw^[k] (realize (2^k) B (array (x + s • unit j))) e =
      Binary.raw^[k] (realize (2^k) B (array x)) e := by
    apply Binary.iterate_reach Binary.raw_reach
    intro a ha
    simp only [realize,array_line,Pi.add_apply,Pi.smul_apply,hz a ha,smul_zero,add_zero]
  unfold hard constraint
  rw [he]

theorem hard_slot (h : ContDiffAt ℝ n (hard N T k B) x)
    (m : Fin n → Source N T k → ℝ) (i : Target N T) (a : Fin n) (j : Source N T k)
    (ha : m a = unit j) (hfar : 4 < dist (coarsePos N T i) (finePos N T k j)) :
    iteratedFDeriv ℝ n (hard N T k B) x m i = 0 := by
  let L : (Target N T → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let f := L ∘ hard N T k B
  have hf : ContDiffAt ℝ n f x := L.contDiff.contDiffAt.comp x h
  have he : (fun t => f (x + eraseDir j t)) = (fun t => f (x+t)) := by
    funext t
    rw [eraseDir_apply,sub_eq_add_neg,← neg_smul,← add_assoc]
    exact hard_translate_zero B i j hfar _ _
  have ht := iterated_affine_at (eraseDir j) hf m
  rw [he,iteratedFDeriv_comp_add_left,add_zero] at ht
  have hu := (iteratedFDeriv ℝ n f x).map_coord_zero
    (m := fun l => eraseDir j (m l)) a (by simp only [ha,eraseDir_unit])
  unfold f at ht hu
  rw [L.iteratedFDeriv_comp_left h le_rfl] at ht hu
  exact ht.trans hu

end KS.Flat
