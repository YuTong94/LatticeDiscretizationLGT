import KSRefinement.RootJet

/-!
# Upper bounds for the forward Morse map and its Jacobian
-/
noncomputable section
namespace KS
open Flat Smooth Decay Grid Filter Topology Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

theorem Smooth.AtBound.identity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {r : ℝ} (hx : ‖x‖ ≤ r) (n : ℕ) : AtBound n id x (max r 1) := by
  cases n with
  | zero => exact AtBound.zero contDiffAt_id (hx.trans (le_max_left ..))
  | succ n =>
    refine AtBound.succ contDiffAt_id hx zero_le_one fun u hu => ?_
    refine (AtBound.const hu).congr (Eventually.of_forall fun y => ?_)
    rw [fixedDir,fderiv_id]
    rfl

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k N T m : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} {v : Source N T k → ℝ} (Q : ShellChart A k)

theorem forward_bound (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ v, ‖v‖ < Q.domainRadius → AtBound n (Q.forward m U) v C := by
  obtain ⟨V,hV⟩ := cell_profile k
  obtain ⟨a,ha⟩ := Q.root_jet hA hR n
  have hp := a.mass_nonneg V
  refine ⟨2^n * a.mass V * max Q.domainRadius 1,by positivity,?_⟩
  intro N T _ _ m U hu v hv
  exact (ha N T m U hu v hv).mulVec (AtBound.identity hv.le n) (hV N T).1

theorem jacobian_bound (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ v, ‖v‖ < Q.domainRadius → ∀ i j,
        AtBound n (fun w => jacobian (Q.forward m U) w i j) v C := by
  obtain ⟨C,hc,h⟩ := Q.forward_bound hA hR (n+1)
  refine ⟨C,hc,?_⟩
  intro N T _ _ m U hu v hv i j
  exact ((h N T m U hu v hv).fixedDir_le (unit_norm j).le).proj i

def correctionCost : KernelCost :=
  ⟨Q.d.ρ,Q.d.G*(Q.d.G*(Q.d.Q*Q.d.V*Q.domainRadius)),Q.d.decay,by
    have := Q.d.growth
    have := Q.d.paired
    have := Q.d.slope
    have := Q.domainRadius_pos
    positivity⟩

theorem jacobian_entry (hu : Q.near U) (hv : ‖v‖ < Q.domainRadius) (m : ℕ)
    (i j : Source N T k) :
    ‖jacobian (Q.forward m U) v i j‖ ≤
      (Q.rootCost.add Q.correctionCost).weight (finePos N T k i) (finePos N T k j) := by
  letI := fineMetric N T k
  have hf := (Q.center_control hu m).2
  have hv' := hv.trans_le Q.P.top.inner_range
  have hr : ExpRows (finePos N T k) (finePos N T k) Q.d.η Q.d.root
      (morseRoot (Q.energy m U) (Q.center m U) v) := (hf.roots v hv'.le).rows
  have hb : ExpRows (finePos N T k) (finePos N T k) Q.d.ρ Q.correctionCost.size
      (morseCorrection (Q.energy m U) (Q.center m U) v) := by
    have hp := Q.d.growth
    have hq := Q.d.paired
    have hd := Q.d.slope
    apply ExpRows.mono (hf.correction_rows hv').1
    dsimp only [correctionCost]
    gcongr
  rw [forward,hf.jacobian_eq hv',Matrix.add_apply,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (le_trans ?_ (KernelCost.weight_add _ _ _ _))
  rw [KernelCost.weight,KernelCost.weight,dist_comm]
  exact add_le_add (hr.decay i j) (hb.decay i j)

end Tile.ShellChart
end KS
