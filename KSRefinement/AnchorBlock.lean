import KSRefinement.CubeGauge
import KSRefinement.BlockCurvature

/-!
# Grouped raw blocks in an anchor tree gauge

The reference path joins the neighboring anchors in the indicated
coordinate direction. All estimates use the covering lattice.
-/
noncomputable section
namespace KS.Binary
open Cover Axial

variable {L δ : ℝ} {U : Links}

theorem Small.grouped (h : Small L U) (k : ℕ) : Small (16^k * L) (Binary.raw^[k] U) := by
  induction k with
  | zero => simpa only [pow_zero,one_mul,Function.iterate_zero_apply] using h
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ih.raw

theorem grouped_regular (h : Axial.Regular δ U) (hd : 0 ≤ δ) (k : ℕ) :
    Axial.Regular (640^k*δ) (Binary.raw^[k] U) := by
  induction k with
  | zero => simpa only [pow_zero,one_mul,Function.iterate_zero_apply] using h
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact raw_regular ih (by positivity)

theorem localized_raw (k : ℕ) (z : Site) (i : Fin 3)
    (h : FlatBox ((2^k:ℕ) • z) (3*2^k) δ U) (hd : 0 ≤ δ) :
    gap (raw^[k] (Axial.gauge (treeFrame ((2^k:ℕ) • z) U) U) (z,i)) ≤
      16^k * (2 * ((3*2^k:ℕ):ℝ) * δ) := by
  have hr : Within ((2^k:ℕ) • z) (3*2^k) (fun V => raw^[k] V (z,i)) :=
    (iterate_reach raw_reach k (z,i)).mono (Nat.mul_le_mul_left 3 (Nat.sub_le _ _))
  exact (congrArg gap (cut_eq hr _)).trans_le ((cut_small h hd).grouped k _)

theorem straight_error (k : ℕ) (z : Site) (i : Fin 3)
    (h : FlatBox ((2^k:ℕ) • z) (3*2^k) δ U) (hd : 0 ≤ δ) :
    gap (raw^[k] U (z,i) *
      (Axial.path ((2^k:ℕ) • z) U ((2^k:ℕ) • Pi.single i (1:ℤ)))⁻¹) ≤
      16^k * (2 * ((3*2^k:ℕ):ℝ) * δ) := by
  have hr := localized_raw k z i h hd
  simpa only [raw_iterate,Axial.gauge,pull_apply,treeFrame,sub_self,path_zero,one_mul,
    step,smul_add,add_sub_cancel_left] using hr

end KS.Binary
