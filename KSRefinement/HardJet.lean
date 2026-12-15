import KSRefinement.ImplicitJet
import KSRefinement.ShellReconstruction

/-!
# A single chart supporting derivative estimates of every finite order

The extra restriction on the patch radius is imposed before selecting
the cutoff. Both the true chart and its sharp fiber formula still apply.
-/
noncomputable section
namespace KS
open Flat Axial Grid Decay Smooth Filter Topology Finset
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

namespace Flat
variable {k N T : ℕ} [NeZero N] [NeZero T] {B : Links} {z : Source N T k → ℝ}

def Radii.Adequate (R : Radii k) := R.d ≤ (hard_derivatives k).choose

theorem adequate_radii (k : ℕ) : ∃ R : Radii k, R.Adequate := by
  obtain ⟨r,g,η,C,hr,_,_,_,_,ho⟩ := hard_chart k
  obtain ⟨d,a,σ,h⟩ := patch_size k (lt_min hr (hard_derivatives k).choose_spec.1)
  refine ⟨⟨r,d,a,σ,g,η,C,⟨{ h with outer := h.outer.trans (min_le_left ..) },?_⟩⟩,
    h.outer.trans (min_le_right ..)⟩
  intro N T _ _ B hb
  exact ho N T (coarseField B) (repeats _)
    (hb.weaken (h.inside.trans (h.outer.trans (min_le_left ..))))

namespace Radii
variable {R : Radii k}

theorem Adequate.hard_bound (hR : R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular R.σ B →
      ∀ z : Source N T k → ℝ, ‖z‖ ≤ R.d → AtBound n (hard N T k B) z C := by
  choose M hm hh using (hard_derivatives k).choose_spec.2
  refine ⟨∑ j ∈ range (n+1), M j,sum_nonneg (fun j _ => (hm j).le),?_⟩
  intro N T _ _ B hb z hz
  have he := hb.weaken (R.valid.size.inside.trans hR)
  have hf (j : ℕ) := hh j N T B he z (hz.trans hR)
  refine ⟨sum_nonneg (fun j _ => (hm j).le),(hf n).1,fun j hj => ?_⟩
  exact (hf j).2.trans (single_le_sum (f := M) (fun i _ => (hm i).le)
    (mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem Adequate.jacobian (hR : R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular R.σ B →
      ∀ z : Source N T k → ℝ, ‖z‖ ≤ R.d →
        MatrixJet n (coarsePos N T) (finePos N T k) a (hardMatrix N T k B) z := by
  obtain ⟨C,hc,h⟩ := hR.hard_bound (n+1)
  refine ⟨KernelCost.finiteRange 4 C hc,?_⟩
  intro N T _ _ B hb z hz
  have hf := h N T B hb z hz
  refine MatrixJet.jacobian_band hf ?_
  filter_upwards [hf.smooth.eventually (by simp)] with y hy
  exact hard_band (hy.differentiableAt (by simp))

def sectionCost (R : Radii k) : KernelCost := ⟨R.η,R.C,R.positive.1,R.positive.2.1.le⟩
def inverseCost (R : Radii k) : KernelCost := ⟨R.η,2,R.positive.1,zero_le_two⟩

def normalMap (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (z : Source N T k → ℝ) :=
  1 + liftMatrix (baseMatrix N T k B) (hardSection N T k B) (hard N T k B) z

def tangentMap (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :=
  levelMatrix (baseMatrix N T k B) (hardSection N T k B) (hard N T k B)

theorem Adequate.normal (hR : R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular R.σ B →
      HardChart N T k B R.r R.g R.η R.C → ∀ z : Source N T k → ℝ, ‖z‖ ≤ R.d →
        MatrixJet n (finePos N T k) (finePos N T k) a (normalMap N T k B) z := by
  obtain ⟨V,hV⟩ := cell_profile k
  obtain ⟨a,ha⟩ := hR.jacobian n
  let e : KernelCost := ⟨1,1,zero_lt_one,zero_le_one⟩
  refine ⟨e.add (R.sectionCost.product (a.add a) V n),?_⟩
  intro N T _ _ B hb hh z hz
  have hs : MatrixJet n (finePos N T k) (coarsePos N T) R.sectionCost
      (fun _ => hardSection N T k B) z := MatrixJet.const hh.bound.sectionRows
  have hf := ha N T B hb z hz
  have hg := ha N T B hb 0 (by rw [norm_zero]; exact R.valid.size.box.pos.le)
  exact (MatrixJet.identity _ 1 zero_lt_one).add
    (hs.mul (hf.sub hg.freeze) (hV N T).2)

theorem Adequate.tangent (hR : R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular R.σ B →
      HardChart N T k B R.r R.g R.η R.C → ∀ z : Source N T k → ℝ, ‖z‖ ≤ R.d →
        MatrixJet n (finePos N T k) (finePos N T k) a (tangentMap N T k B) z := by
  obtain ⟨V,hV⟩ := cell_profile k
  obtain ⟨a,ha⟩ := hR.normal n
  refine ⟨(a.inverse R.inverseCost V n).product R.sectionCost V n,?_⟩
  intro N T _ _ B hb hh z hz
  have hk : MatrixJet n (finePos N T k) (finePos N T k) R.sectionCost
      (fun _ => hardKernel N T k B) z := MatrixJet.const hh.kernelRows
  obtain ⟨hi,_,hr,_⟩ := hh.chart.inverse (hz.trans R.valid.size.outer)
  have hd : (normalMap N T k B z).det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hi
  have hin := (ha N T B hb hh z hz).inverse (hV N T).1 hd (b := R.inverseCost) hr
  exact hin.mul hk (hV N T).1

end Radii
end Flat

theorem Tile.adequate_chart {S : Block.Schedule} (A : Block.Interaction S)
    (ha : A.Regular) (k : ℕ) : ∃ Q : Tile.ShellChart A k, Q.R.Adequate := by
  obtain ⟨R,hR⟩ := adequate_radii k
  obtain ⟨d,hd⟩ := classical_morse A ha k
  exact ⟨⟨R,d,Tile.sliceRadii R d,hd⟩,hR⟩

end KS
