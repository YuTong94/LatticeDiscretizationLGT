import KSRefinement.SylvesterJet
import KSRefinement.AverageJet

/-!
# Higher derivatives of the canonical positive root on the Morse chart
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Smooth Decay Grid Filter Topology Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k N T m : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} {v : Source N T k → ℝ} (Q : ShellChart A k)

def root (m : ℕ) (U : SpaceTime N T) := morseRoot (Q.energy m U) (Q.center m U)
def forward (m : ℕ) (U : SpaceTime N T) := morseMap (Q.energy m U) (Q.center m U)
def rootCost : KernelCost := ⟨Q.d.η,Q.d.root,Q.d.rate,Q.d.root_pos.le⟩

theorem root_smooth (hu : Q.near U) (hv : ‖v‖ < Q.domainRadius) (m n : ℕ)
    (i j : Source N T k) : ContDiffAt ℝ n (fun z => Q.root m U z i j) v := by
  letI := fineMetric N T k
  exact contDiffAt_pi.mp ((Q.center_control hu m).2.root_smooth
    (hv.trans_le Q.P.top.inner_range) n) (i,j)

theorem root_jet (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ v, ‖v‖ < Q.domainRadius →
        MatrixJet n (finePos N T k) (finePos N T k) a (Q.root m U) v := by
  induction n with
  | zero =>
    refine ⟨Q.rootCost,?_⟩
    intro N T _ _ m U hu v hv i j
    letI := fineMetric N T k
    have hs : ExpRows (finePos N T k) (finePos N T k) Q.d.η Q.d.root (Q.root m U v) :=
      ((Q.center_control hu m).2.roots v (hv.le.trans Q.P.top.inner_range)).rows
    refine AtBound.zero (by simpa using Q.root_smooth hu hv m 0 i j) ?_
    rw [Real.norm_eq_abs,KernelCost.weight,dist_comm]
    exact hs.decay i j
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨a,ha⟩ := Q.average_jet hA hR (n+1)
    obtain ⟨V,hV⟩ := cell_profile k
    refine ⟨a.rootStep b Q.rootCost V n Q.d.decay Q.d.paired.le,?_⟩
    intro N T _ _ m U hu v hv
    letI := fineMetric N T k
    have hs := (Q.center_control hu m).2
    have hh : V.Controls (id : Source N T k → Source N T k) :=
      fun θ hθ i => (hV N T).1 θ hθ (finePos N T k i)
    have h0 : MatrixJet n id id b (Q.root m U) v := hb N T m U hu _ hv
    have hf : MatrixJet (n+1) id id a (morseMatrix (Q.energy m U) (Q.center m U)) v :=
      ha N T m U hu _ hv
    refine hs.control.step_jet hh (hs.roots v (hv.le.trans Q.P.top.inner_range)) h0 hf
      (Q.root_smooth hu hv m (n+1)) ?_
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hv)] with w hw
    exact hs.square w (le_trans (le_of_lt hw) Q.P.top.inner_range)

end KS.Tile.ShellChart
