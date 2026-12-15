import KSRefinement.RouteJoint

/-!
# One-step bounds for the physical connection

Keeping the Gaussian term gives a square estimate suitable for
induction. Subtracting the quadratic response to the Gaussian input
gives the sharper cubic and mixed bounds used for the residual.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}

open ScalePair
variable {v Z : R.Conn (j+1)} {w z : R.Axes j → ℝ}

def driftCost (N k : ℕ) (C μ K : ℝ) := C * (compareRadiusCost N k μ + 4*K^2 + K)
def residualCost (N k : ℕ) (C μ K : ℝ) :=
  C * (compareRadiusCost N k μ + 8*K^3 + K + 8*K^2)

theorem driftCost_nonneg (N k : ℕ) (μ : ℝ) (hc : 0 ≤ C) (hk : 0 ≤ K) :
    0 ≤ driftCost N k C μ K := by
  unfold driftCost
  have := compareRadiusCost_nonneg N k μ
  positivity

theorem residualCost_nonneg (N k : ℕ) (μ : ℝ) (hc : 0 ≤ C) (hk : 0 ≤ K) :
    0 ≤ residualCost N k C μ K := by
  unfold residualCost
  have := compareRadiusCost_nonneg N k μ
  positivity

omit [NeZero T] in
theorem compareRadius_slip (hj : j ≤ R.J) (hm : 0 < μ) :
    R.side j * exp (-μ * R.compareRadius j) ≤
      compareRadiusCost N k μ * slip (R.limit R.J) (R.limit j) := by
  apply (R.compareRadius_decay j hm).trans
  have H := (scales hj).inverse_slip
  rw [R.limit_power] at H
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left H (compareRadiusCost_nonneg ..)

theorem JointSize.small {p q : R.Pair j} {t : ℝ} (h : R.JointSize j K p q)
    (hj : j ≤ R.J) (ht : 0 < t) (hu : 2*K/t < R.limit R.J) : ‖p‖ < t :=
  scaled_small (scales hj) h.nonneg ht hu (by rw [R.limit_power]; exact h.actual)

theorem step_bound (hj : j < R.J) (h : StepControl hA k s C μ)
    (hp : ‖R.incoming j v w‖ < s) (ρ : ℝ) (z : R.Axes j → ℝ) (q : R.Pair j) :
    let p := R.incoming j v w
    ‖R.successor hA j v w - (R.propagate S j (j+1) v + R.fresh hA ρ j z) -
      R.response hA j q q‖ ≤ C * (R.side j * exp (-μ * R.compareRadius j) +
      R.side j * ‖p‖^3 + R.side j * ‖w - R.normalScale ρ j z‖ +
      R.side j * ‖p-q‖ * (‖p‖+‖q‖)) := by
  intro p
  apply (step_expansion hj (h.step hj) hp (R.compareRadius_pos j).le
    (compareRadius_fits hj) ρ z q).trans_eq
  ring

theorem JointSize.drift_step (hj : j < R.J) (h : StepControl hA k s C μ)
    (a : R.JointSize j K (R.incoming j v w) (R.incoming j Z (R.normalScale ρ j z)))
    (hu : 2*K/min s 1 < R.limit R.J) :
    ‖R.successor hA j v w - (R.propagate S j (j+1) v + R.fresh hA ρ j z)‖ ≤
      driftCost N k C μ K * price (R.limit R.J) (R.limit j) := by
  let p := R.incoming j v w
  have H := scales hj.le
  have hp := a.small hj.le (lt_min h.radius zero_lt_one) hu
  have hb := step_bound hj h (hp.trans_le (min_le_left ..)) ρ z 0
  simp only [map_zero,ContinuousLinearMap.zero_apply,sub_zero,norm_zero,add_zero] at hb
  have h₂ := H.quadratic_bound (C := K) (norm_nonneg p) (by rw [R.limit_power]; exact a.actual)
  rw [R.limit_power] at h₂
  have h₃ := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg p) (hp.le.trans (min_le_right ..)) (show 2 ≤ 3 by decide))
    (R.side_pos j).le).trans h₂
  have he := (compareRadius_slip hj.le h.rate).trans
    (mul_le_mul_of_nonneg_left H.slip_price (compareRadiusCost_nonneg ..))
  have hn := a.noise.trans (mul_le_mul_of_nonneg_left H.slip_price a.nonneg)
  rw [sq (‖p‖),← mul_assoc] at h₂
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add he h₃) hn) h₂)
    h.nonneg).trans_eq
  unfold driftCost
  ring

theorem JointSize.residual_step (hj : j < R.J) (h : StepControl hA k s C μ)
    (a : R.JointSize j K (R.incoming j v w) (R.incoming j Z (R.normalScale ρ j z)))
    (hu : 2*K/min s 1 < R.limit R.J) :
    let q := R.incoming j Z (R.normalScale ρ j z)
    ‖R.successor hA j v w - (R.propagate S j (j+1) v + R.fresh hA ρ j z) -
      R.response hA j q q‖ ≤ residualCost N k C μ K * residue (R.limit R.J) (R.limit j) := by
  intro q
  let p := R.incoming j v w
  have H := scales hj.le
  have hp := a.small hj.le (lt_min h.radius zero_lt_one) hu
  have h₃ := H.cubic_bound a.nonneg (norm_nonneg p) (by rw [R.limit_power]; exact a.actual)
  have hm := H.mixed_bound (d := ‖p-q‖) a.nonneg (norm_nonneg p) (norm_nonneg q)
    (by rw [R.limit_power]; exact a.actual) (by rw [R.limit_power]; exact a.proposed)
    (by rw [R.limit_power]; exact a.difference)
  rw [R.limit_power] at h₃ hm
  have he := (compareRadius_slip hj.le h.rate).trans
    (mul_le_mul_of_nonneg_left H.slip_residue (compareRadiusCost_nonneg ..))
  have hn := a.noise.trans (mul_le_mul_of_nonneg_left H.slip_residue a.nonneg)
  apply (step_bound hj h (hp.trans_le (min_le_left ..)) ρ z q).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add he h₃) hn) hm)
    h.nonneg).trans_eq
  unfold residualCost
  ring

end KS.Tile.Route
