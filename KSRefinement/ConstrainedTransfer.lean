import KSRefinement.BoxTangent

/-!
# Cross-period comparison of the constrained energy gradient

The derivative of the constrained lift, the fine interaction force and
the normal penalty are compared separately. The estimate holds at all
input pairs inside the respective uniform Morse domains.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Cover Grid Axial Decay Real Trial Block Box
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L : ℝ}
  {x : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

theorem box_fields (hu : Q.near U) (hv : Q.near W) (he : Agrees z y R (lift U) (lift W)) :
    Box.Fields Q.R z y R (lift U) (lift W) :=
  ⟨repeats U,repeats W,he,(Q.regular hu).weaken Q.P.top.regular,
    (Q.regular hv).weaken Q.P.top.regular,Q.chart_lift hu,Q.chart_lift hv⟩

theorem solution_strict (hu : Q.near U) (hx : Q.Inside m U x) : ‖Q.solution U x‖ < 1/3 :=
  (Q.solution_cap hu hx).trans_lt (Q.P.cap_inside.trans_le (min_le_right ..))

theorem energy_grad (hA : A.Regular) (hu : Q.near U) (hx : Q.Inside m U x) :
    gradVec (Q.energy m U) x =
      (Radii.tangentMap N T k (lift U) (Q.solution U x))ᵀ *ᵥ
        gradVec (freeEnergy A m 0 (lift U)) (Q.solution U x) +
        flatProjection (baseMatrix N T k (lift U)) *ᵥ x := by
  have he := (Q.P.top.derivative (by linarith : 2*(Q.P.σ^2/2) ≤ Q.P.σ^2)
    (Q.retained hu) (Q.center_control hu m) hx).1
  have hf := (Q.free_action_smooth hA hu hx 1).differentiableAt (by simp)
  have hh := Q.R.valid.chart N T _ (Q.field_regular hu)
  change gradVec (fun v => (Q.freeAction m U ∘ Q.solution U) v +
    normalEnergy (baseMatrix N T k (coarseField (readB U))) v) x = _
  rw [gradVec_add (hf.comp x he.differentiableAt)
    ((normalEnergy_smooth _ 1).differentiable (by simp) _),gradVec_comp hf he,
    gradVec_normal (L := baseMatrix N T k (coarseField (readB U))) hh.chart.right]
  simp only [freeAction,solution,solutionMatrix,Radii.tangentMap,readB,coarseField,
    (Torus.chart _ _).pack_read]

def displacementCost (H : HardControl Q.R) (η L : ℝ) :=
  solveCost η H.size Q.R.C (2*Q.d.a) Q.R.r L

theorem displacement_nonneg (H : HardControl Q.R) (η : ℝ) (hl : 0 ≤ L) :
    0 ≤ Q.displacementCost H η L := by
  have hC := Q.R.positive.2.1
  have hK := kernelCost_pos η H.cost hC
  have hb := boundaryCost_nonneg η
  have hr := Q.R.valid.size.box.pos.trans_le Q.R.valid.size.outer
  have ha := Q.d.radius
  unfold displacementCost solveCost
  positivity

theorem displacement_transfer (H : HardControl Q.R) (hu : Q.near U) (hv : Q.near W)
    (hx : Q.Inside m U x) (hw : Q.Inside m W w)
    (hz : Box.Fits N T R) (hy : Box.Fits M P R) (he : Agrees z y R (lift U) (lift W))
    (hη : 0 ≤ η) (ht : η ≤ H.rate) (hL : 0 ≤ L)
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (x - (fineMap k z y hz hy).mat *ᵥ w)) :
    InteriorError (finePos N T k) (Flat.position z) R η (Q.displacementCost H η L)
      (Q.solution U x - (fineMap k z y hz hy).mat *ᵥ Q.solution W w) :=
  Q.solution_transfer hu hv (H.base (Q.box_fields hu hv he).regular)
    (H.base (Q.box_fields hu hv he).regular') H.cost hx hw hz hy he hη
    (ht.trans H.unit) (ht.trans H.chart) hL hi

def GradientComparison (η L D : ℝ) :=
  ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m : ℕ,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P), Q.near U → Q.near W →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Box.Fits N T R) (hy : Box.Fits M P R),
    Agrees z y R (lift U) (lift W) →
    ∀ (x : Source N T k → ℝ) (w : Source M P k → ℝ), Q.Inside m U x → Q.Inside m W w →
    InteriorError (finePos N T k) (Flat.position z) R η L (x - (fineMap k z y hz hy).mat *ᵥ w) →
    InteriorError (finePos N T k) (Flat.position z) R η D
      (gradVec (Q.energy m U) x - (fineMap k z y hz hy).mat *ᵥ gradVec (Q.energy m W) w)

theorem gradient_transfer (hA : A.Regular) (H : HardControl Q.R)
    (hη : 0 ≤ η) (ht : η ≤ H.rate) (hμ : η ≤ S.μ/12) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ Q.GradientComparison η L D := by
  obtain ⟨C,hC,h₁⟩ := free_transfer A hA k
  obtain ⟨a,ha⟩ := free_jet A hA k 0
  let D := Q.displacementCost H η L
  have hd := Q.displacement_nonneg H η hL
  have hc := Q.R.positive.2.1
  have hb := kernelCost_pos η H.cost hc
  have hk := H.normal_nonneg η hd
  have hu := a.nonneg
  have hm := Q.d.radius
  refine ⟨Q.R.C * 2 * (C*(D+1)) + H.tangentCost η D * a.size +
    (Q.R.C*L + kernelCost η H.size Q.R.C * (2*Q.d.a)),?_,?_⟩
  · unfold HardControl.tangentCost D
    positivity
  intro N T M P _ _ _ _ m U W hU hW z y R hz hy he x w hx hw hi
  have hf := Q.box_fields hU hW he
  have hs := Q.displacement_transfer H hU hW hx hw hz hy he hη ht hL hi
  have hj := H.tangent hf (Q.solution_small hU hx) (Q.solution_small hW hw) hη ht hd hs
  have hx' := Q.solution_strict hU hx
  have hw' := Q.solution_strict hW hw
  have hg := h₁ N T M P _ _ hf.left hf.right z y R hz hy he m (t := 0) (by norm_num)
    _ _ hx' hw' hη hμ hd hs
  have ht' := ht.trans H.chart
  have hT := hj.apply hg (ha M P _ m (t := 0) (by norm_num) _ hw').1.value
    (tangent_rows (a := Q.R) hf.chart (Q.solution_small hU hx)) hη ht' (by positivity)
  have hp := (he.kernel_transfer hz hy hf.left hf.right (H.base hf.regular)
    (H.base hf.regular') hf.chart hf.chart' hη (ht.trans H.unit) ht' H.cost).1
  have hP := hp.apply hi (Q.inside_norm hW hw) hf.chart.bound.projection hη ht' hL
  rw [Q.energy_grad hA hU hx,Q.energy_grad hA hW hw,Matrix.mulVec_add,add_sub_add_comm]
  exact hT.add hP

end KS.Tile.ShellChart
