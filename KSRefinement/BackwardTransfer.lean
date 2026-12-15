import KSRefinement.ForwardTransfer

/-!
# Cross-period stability of the inverse Morse substitution

Compare the forward maps at an exactly copied displacement. The
inverse bound on the first torus controls the discrepancy between
the two actual inverse images. The input coordinates can be arbitrary
outside the shared box.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Grid Axial Decay Real Trial Block Box Smooth
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L C D : ℝ}
  {v u : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

theorem forward_lower (hu : Q.near U)
    (hv : ‖v‖ < Q.bufferRadius) (hw : ‖u‖ < Q.bufferRadius)
    (hη : 0 ≤ η) (ht : η ≤ Q.d.ρ) (hd : 0 ≤ D)
    (h : InteriorError (finePos N T k) (Flat.position z) R η D
      (Q.forward m U v - Q.forward m U u)) :
    InteriorError (finePos N T k) (Flat.position z) R η (2*(Q.d.inverse*D)) (v-u) := by
  letI := fineMetric N T k
  have h₁ := (Q.center_control hu m).2
  have h₂ := h₁.level Q.d.window
  have hc : LevelChart (finePos N T k) (Q.root m U 0) (Q.root m U 0)⁻¹ (Q.forward m U)
      Q.d.domain Q.d.ρ := ⟨h₂.right,h₂.radius,h₂.decay,h₂.smooth,h₂.rows,h₂.columns⟩
  have hr : ExpRows (finePos N T k) (finePos N T k) Q.d.ρ Q.d.inverse (Q.root m U 0)⁻¹ :=
    h₁.root_inverse (by simpa using Q.d.radius.le)
  refine hc.interior (hv.trans (Q.buffer_lt.trans Q.domain_lt)).le
    (hw.trans (Q.buffer_lt.trans Q.domain_lt)).le hη ht (mul_nonneg Q.d.inverse_pos.le hd) ?_
  rw [hc.square_rectify,hc.square_rectify,← Matrix.mulVec_sub]
  exact h.mulVec hr hη ht hd

def shiftInput (m : ℕ) (U : SpaceTime N T) (x : Source N T k → ℝ) :=
  Q.backward m U (trimBox Q.P.u x)

theorem shift_inside (hu : Q.near U) (m : ℕ) (v : Source N T k → ℝ) :
    ‖Q.shiftInput m U v‖ < Q.innerRadius :=
  Q.backward_inner hu (trimBox_tight Q.P.cutoff v) m

theorem inner_buffer : Q.innerRadius < Q.bufferRadius := by
  unfold bufferRadius
  linarith [Q.inner_lt]

theorem forward_shift (hu : Q.near U) (m : ℕ) (v : Source N T k → ℝ) :
    Q.forward m U (Q.shiftInput m U v) = trimBox Q.P.u v := by
  letI := fineMetric N T k
  exact ((Q.center_control hu m).2.solve Q.d.window
    ((trimBox_strict Q.P.cutoff v).trans Q.P.top.room)).2.1

theorem trim_error (hz : Box.Fits N T R) (hy : Box.Fits M P R)
    (hm : Matches z y R v w) (η : ℝ) :
    InteriorError (finePos N T k) (Flat.position z) R η Q.P.u
      (trimBox Q.P.u v - (fineMap k z y hz hy).mat *ᵥ trimBox Q.P.u w) := by
  intro i
  rw [Pi.sub_apply,BoxMap.mulVec_apply]
  split
  next hi =>
    rw [show trimBox Q.P.u v i = trimBox Q.P.u w ((fineMap k z y hz hy).send i) from
      congrArg (trim Q.P.u) (hm i hi),sub_self,abs_zero,mul_zero]
    exact Q.P.cutoff.le
  next hi =>
    rw [innerWeight,clearance_outside (le_of_not_ge hi),mul_zero,exp_zero,one_mul,sub_zero,
      ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (trimBox_size Q.P.cutoff _)

def ShiftComparison (s η D : ℝ) :=
  ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m : ℕ,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Box.Fits N T R) (hy : Box.Fits M P R),
    Agrees z y R (lift U) (lift W) →
    ∀ (v : Source N T k → ℝ) (w : Source M P k → ℝ), Matches z y R v w →
    InteriorError (finePos N T k) (Flat.position z) R η D
      (Q.shiftInput m U v - (fineMap k z y hz hy).mat *ᵥ Q.shiftInput m W w)

theorem backward_transfer (hA : A.Regular) (ha : Q.R.Adequate) (B : Q.ComparisonScale) :
    ∃ D : ℝ, 0 ≤ D ∧ Q.ShiftComparison B.radius (B.rate/2) D := by
  obtain ⟨D,hd,h⟩ := Q.forward_transfer hA ha B B.pos.le le_rfl (le_refl 0)
  have := Q.d.inverse_pos
  have := Q.P.cutoff
  refine ⟨2*(Q.d.inverse*(Q.P.u+D)),by positivity,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hz hy he v w hm
  let F := fineMap k z y hz hy
  let b := Q.shiftInput m W w
  have hu' : Q.near U := hu.weaken B.near
  have hw' : Q.near W := hw.weaken B.near
  have hb : ‖b‖ < Q.bufferRadius := (Q.shift_inside hw' m w).trans Q.inner_buffer
  have hc := (F.mul_norm b).trans_lt hb
  have hf := h N T M P m U W hu hw z y R hz hy he _ _ hc hb (by intro i; simp [F])
  have hh := Q.trim_error hz hy hm (B.rate/2)
  rw [← Q.forward_shift hu' m v,← Q.forward_shift hw' m w] at hh
  have hg := hh.sub hf
  rw [sub_sub_sub_cancel_right] at hg
  exact Q.forward_lower hu' ((Q.shift_inside hu' m v).trans Q.inner_buffer) hc
    (half_pos B.pos).le ((half_le_self B.pos.le).trans B.inverse) (by positivity) hg

end KS.Tile.ShellChart
