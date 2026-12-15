import KSRefinement.RatioTilt

/-!
# Stability of the contraction sum from thirteen derivatives

Along the affine segment between two tilts the parameter ranges from
zero to the small comparison factor. Dividing the difference by this
factor bounds the mixed derivatives uniformly along the segment.
-/
noncomputable section
namespace KS.Shell
open Smooth Metric
variable {J X : Type} [Fintype J] [DecidableEq J] [DecidableEq X]
  {f g : ℕ → Row J → ℝ} {δ C D : ℝ}

def blendCost (C D : ℝ) :=
  AtBound.compCost 13 C 1 + 2^13 * 1 * AtBound.compCost 13 D 1

theorem blend_cost {u v : ℕ → ℝ} (hu : Subexponential u) (hv : Subexponential v) :
    Subexponential (fun i => blendCost (u i) (v i)) := by
  have h₁ := Subexponential.const zero_le_one
  exact (hu.compose h₁ 13).add ((Subexponential.const (by positivity)).mul (hv.compose h₁ 13))

theorem loop_change (hδ : 0 < δ) (hb : δ ≤ 1)
    (hg : ∀ j, AtBound 13 (g j) 0 C)
    (hd : ∀ j, AtBound 13 (fun y => f j y - g j y) 0 (D * δ)) (d : ℕ) (p : J → X) (z : X) :
    ‖loopSource p f d z - loopSource p g d z‖ ≤
      sourceCost 1 (Fintype.card J) (blendCost C D) * δ := by
  let w (j : ℕ) (v : ℝ × Row J) := g j v.2 + v.1 * (δ⁻¹ • (f j v.2 - g j v.2))
  let F (x : ℝ) := loopSource p (fun j y => w j (x,y)) d z
  have h₁ (x : ℝ) (hx : x ∈ closedBall (0:ℝ) 1) :
      AtBound 1 F x (sourceCost 1 (Fintype.card J) (blendCost C D)) := by
    have he := mem_closedBall_zero_iff.mp hx
    refine loop_parameter_bound (n := 1) (v := w) (fun j => ?_) he d p z
    have hy : ‖(x,(0:Row J))‖ ≤ 1 := norm_prod_le_iff.mpr ⟨he,by simp⟩
    have hid := AtBound.unitBall hy 13
    have hh := (hd j).smul δ⁻¹
    rw [abs_of_pos (inv_pos.mpr hδ),mul_comm D,inv_mul_cancel_left₀ hδ.ne'] at hh
    have h₂ := AtBound.comp (f := Prod.snd) (x := (x,0)) (hg j) hid.snd
    have h₃ := AtBound.comp (f := Prod.snd) (x := (x,0)) hh hid.snd
    exact h₂.add (hid.fst.mul h₃)
  have h₂ : δ ∈ closedBall (0:ℝ) 1 := mem_closedBall_zero_iff.mpr
    ((Real.norm_of_nonneg hδ.le).le.trans hb)
  have h₃ : (0:ℝ) ∈ closedBall (0:ℝ) 1 := mem_closedBall_self zero_le_one
  have h := (convex_closedBall (0:ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h₁ x hx).smooth.differentiableAt (by simp))
    (fun x hx => (h₁ x hx).derivative.value) h₃ h₂
  have he : (fun j y => w j (δ,y)) = f := by
    funext j y
    simp only [w,smul_eq_mul,mul_inv_cancel_left₀ hδ.ne',add_sub_cancel]
  have hz : (fun j y => w j (0,y)) = g := by funext j y; simp [w]
  unfold F at h
  rwa [he,hz,sub_zero,Real.norm_of_nonneg hδ.le] at h

end KS.Shell
