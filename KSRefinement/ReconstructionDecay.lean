import KSRefinement.ReconstructionTaylor
import KSRefinement.ReconstructionCut
import KSRefinement.TaylorTail

/-!
# Local Taylor coefficients for a single reconstruction step

The error from discarding distant variables is small in operator
norm. In particular the Hessian estimate is simultaneous in both
arguments, with no loss depending on the number of variables.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real
open Cover
variable {i : ℕ} {p q : ChartData N T k}

theorem copyAxis_self (z : Point N T) (e : Source N T k) : copyAxis k z z e = e := by
  refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl
  change copyFine k z z e.1.val.1 = _
  rw [copyFine,Box.copy,project_signed,add_sub_cancel,place_self]

theorem local_patch (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost,
    ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m i, ∀ p q : ChartData N T k,
      ‖p‖ < s → ‖q‖ < s → ∀ R, 0 ≤ R → Box.Fits (i+1) (i+1) R →
      ∀ e, DataAgrees (pairRoot N T k e) R p q →
      ‖Q.localAngles m i p e - Q.localAngles m i q e‖ ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨s,hs,a,h⟩ := Q.angle_locality hA ha
  refine ⟨s/12,by positivity,a,?_⟩
  intro N T _ _ m i p q hp hq R hr hy e he
  let z := pairRoot N T k e
  have hv := angles_small ((pullCoarse_norm z p.1).trans ((norm_fst_le p).trans hp.le))
  have hw := angles_small ((pullCoarse_norm z q.1).trans ((norm_fst_le q).trans hq.le))
  have hf := h (i+1) (i+1) (i+1) (i+1) m _ _ (hv.regular 0) (hw.regular 0)
    0 0 R hr hy hy (periodic_match hy hy 0 0 he.coarse) _ _ (he.matches hy 0)
    _ (centralAxis_root i e)
  rw [copyAxis_self] at hf
  rw [Real.norm_eq_abs]
  exact hf

def TruncationBound (a : KernelCost) :=
  ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m i, ∀ R : ℝ, 0 ≤ R → Box.Fits (i+1) (i+1) R →
  ∀ e : Source N T k,
  let L := retain k (pairRoot N T k e) R
  (∀ u, ‖Q.firstAngle N T m i u e - Q.firstAngle N T m i (L u) e‖ ≤
      a.size * exp (-a.rate*R) * ‖u‖) ∧
  (∀ u v, ‖Q.secondAngle N T m i u v e - Q.secondAngle N T m i (L u) (L v) e‖ ≤
      a.size * exp (-a.rate*R) * ‖u‖ * ‖v‖)

theorem truncation_bound (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ a : KernelCost, Q.TruncationBound a := by
  obtain ⟨s,C,hs,hc,h⟩ := Q.local_derivatives hA ha 3
  obtain ⟨t,ht,a,hh⟩ := Q.local_patch hA ha
  obtain ⟨b,hb⟩ := coefficient_tail a (lt_min hs ht) hc
  refine ⟨b,?_⟩
  intro N T _ _ m i R hr hy e L
  exact hb _ _ (Q.localAngles m i) (ContinuousLinearMap.proj e) L R
    (fun x hx => h N T m i x (hx.trans_le (min_le_left ..)))
    (fun y => norm_le_pi_norm y e) (retain_norm k _ R) hr
    (fun x hx => hh N T m i x (L x) (hx.trans_le (min_le_right ..))
      ((retain_norm k _ R x).trans_lt (hx.trans_le (min_le_right ..))) R hr hy e
      (retain_agrees _ _ _))

end KS.Tile.ShellChart
