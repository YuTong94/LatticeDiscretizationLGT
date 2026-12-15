import KSRefinement.HessianTransfer

/-!
# Comparing the averaged Hessians in Morse's energy identity

Integration is performed on the original segment in each shell.
A single weighted comparison works for the entire segment since
its parameter is between zero and one.
-/
noncomputable section
namespace KS
open Flat Grid Axial Decay Real Trial Block Smooth Set
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

theorem Decay.InteriorError.scale {I Z : Type} [PseudoMetricSpace Z]
    {p : I → Z} {z : Z} {R η L t : ℝ} {x : I → ℝ}
    (h : InteriorError p z R η L x) (ht : |t| ≤ 1) : InteriorError p z R η L (t • x) := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht)
    (innerWeight_pos ..).le).trans (h i)

namespace Tile.ShellChart
open Box

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L C D t : ℝ}
  {v : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

def weightedPath (m : ℕ) (U : SpaceTime N T) (v : Source N T k → ℝ) (t : ℝ) :=
  morseWeight t • hessian (Q.energy m U) (Q.center m U + t • v)

theorem weighted_continuous (hu : Q.near U) (hv : ‖v‖ < Q.bufferRadius) (m : ℕ)
    (i j : Source N T k) :
    ContinuousOn (fun t => Q.weightedPath m U v t i j) (Icc 0 1) := by
  intro t ht
  have hx := Q.on_segment (hv.trans Q.buffer_lt) m U t ht
  have hs := (Q.center_control hu m).1.smooth _ (Q.inside_norm hu hx)
  have hc := (hessian_smooth hs i j 0).continuousAt
  exact (continuous_morseWeight.continuousAt.smul (hc.comp (f := fun r : ℝ =>
    Q.center m U + r • v) (continuousAt_const.add (continuousAt_id.smul
      continuousAt_const)))).continuousWithinAt

theorem buffer_segment (hv : ‖v‖ < Q.bufferRadius) (m : ℕ) (U : SpaceTime N T)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖Q.center m U + t • v - Q.center m U‖ < Q.bufferRadius := by
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv

theorem average_transfer (hη : 0 ≤ η) (hd : 0 ≤ D)
    (hh : Q.HessianComparison η (C+L) D)
    (hu : Q.near U) (hw : Q.near W) (hz : Box.Fits N T R) (hy : Box.Fits M P R)
    (he : Agrees z y R (lift U) (lift W))
    (hc : InteriorError (finePos N T k) (Flat.position z) R η C
      (Q.center m U - (fineMap k z y hz hy).mat *ᵥ Q.center m W))
    (hv : ‖v‖ < Q.bufferRadius) (hw' : ‖w‖ < Q.bufferRadius)
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (v - (fineMap k z y hz hy).mat *ᵥ w)) :
    let F := fineMap k z y hz hy
    Transfers (finePos N T k) (Flat.position z) R (η/2) (2*D) F.mat F.mat
      (morseMatrix (Q.energy m U) (Q.center m U) v)
      (morseMatrix (Q.energy m W) (Q.center m W) w) := by
  apply integrated_defect (F := Q.weightedPath m U v) (H := Q.weightedPath m W w)
    (Q.weighted_continuous hu hv m) (Q.weighted_continuous hw hw' m)
  intro t ht
  have h := hh N T M P m U W hu hw z y R hz hy he _ _
    (Q.buffer_segment hv m U ht) (Q.buffer_segment hw' m W ht)
    (by
      rw [Matrix.mulVec_add,Matrix.mulVec_smul,add_sub_add_comm,← smul_sub]
      exact hc.add (hi.scale (by rw [abs_of_nonneg ht.1]; exact ht.2)))
  have ht' : |morseWeight t| ≤ 2 := by
    rw [morseWeight,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  exact (h.smul (morseWeight t)).weaken (by positivity) le_rfl
    (mul_le_mul_of_nonneg_right ht' hd)

end Tile.ShellChart
end KS
