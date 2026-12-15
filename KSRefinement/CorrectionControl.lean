import KSRefinement.PointControl

/-!
# Control of the logarithm of the hard-coordinate Jacobian
-/
noncomputable section
namespace KS
open Flat Axial Grid Block Trial Filter Topology Smooth Decay
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

namespace Flat.Radii
variable {N T k n : ℕ} [NeZero N] [NeZero T] {R : Radii k} {B : Links}
  {a : KernelCost} {z : Source N T k → ℝ}

theorem normal_response (hh : HardChart N T k B R.r R.g R.η R.C)
    (hz : ‖z‖ ≤ R.d)
    (ha : MatrixJet 1 (finePos N T k) (finePos N T k) a (normalMap N T k B) z) :
    letI := fineMetric N T k
    RowResponse a (normalMap N T k B) z := by
  letI := fineMetric N T k
  have hx := hz.trans R.valid.size.outer
  let F := rectify (baseMatrix N T k B) (hardSection N T k B) (hard N T k B)
  have he : jacobian F =ᶠ[𝓝 z] normalMap N T k B := by
    filter_upwards [(hh.chart.smooth z hx 1).eventually (by simp)] with y hy
    exact jacobian_derivative (rectify_derivative _ _ (hy.differentiableAt (by simp)))
  have hf : ContDiffAt ℝ 2 F z := hh.chart.smooth_forward hx 2
  have hj : MatrixJet 1 id id a (jacobian F) z := ha.congr he
  exact (RowResponse.jacobian hf hj).congr he.symm

theorem Adequate.correction (hR : R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B : Torus.Bond N T → Wilson.SU2, Axial.Regular R.σ (coarseField B) →
      ∀ z : Source N T k → ℝ, ‖z‖ ≤ R.d → ∀ i,
        PointControl n (finePos N T k) (finePos N T k i) a
          (fun y => correctionEntry k B y i) z := by
  obtain ⟨V,hV⟩ := cell_profile k
  obtain ⟨a,ha⟩ := hR.normal (n+1)
  refine ⟨a.logCost R.inverseCost a V n,?_⟩
  intro N T _ _ B hB z hz i
  letI := fineMetric N T k
  have hh := R.valid.chart N T B hB
  have hx := hz.trans R.valid.size.outer
  have hm := ha N T _ hB hh z hz
  have hr := normal_response (R := R) hh hz (hm.lower (Nat.succ_le_succ (Nat.zero_le n)))
  have hl : LogBounds R.η (1/2) 2 (normalMap N T k (coarseField B) z) :=
    small_log R.positive.1.le (hh.chart.rows _ hx) (hh.chart.columns _ hx)
  have hp : V.Controls (id : Source N T k → Source N T k) :=
    fun θ hθ l => (hV N T).1 θ hθ (finePos N T k l)
  have hj : MatrixJet (n+1) id id a (normalMap N T k (coarseField B)) z := hm
  have hh' := hj.diagonal (b := R.inverseCost) hp hl hr i
  exact ⟨hh'.bound,hh'.first⟩

end Flat.Radii

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k : ℕ} (Q : ShellChart A k)

theorem correction_control (hA : A.Regular) (hR : Q.R.Adequate) {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ i w, PointControl n (finePos N T k) (finePos N T k i) a
        (fun y => correctionEntry k (readB U) (Q.free m U y) i) w := by
  obtain ⟨a,ha⟩ := hR.correction n
  obtain ⟨C,hc,hJ⟩ := Q.uniform_free
  obtain ⟨D,_,h⟩ := Q.free_bound hA hR n
  let b : KernelCost := ⟨Q.rate,C,Q.rate_pos,hc.le⟩
  refine ⟨PointControl.chainCost a b n D,?_⟩
  intro N T _ _ m U hu i w
  have he := ha N T _ (Q.field_regular hu) _
    ((Q.cap_bound hu m w).trans (Q.P.cap_inside.le.trans (min_le_left ..))) i
  exact he.comp (b := b) (h N T m U hu w) (hJ N T m U hu w).2 hn

end Tile.ShellChart
end KS
