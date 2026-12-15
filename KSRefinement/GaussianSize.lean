import KSRefinement.RoutePowers

/-!
# Deterministic Gaussian bound outside the coordinate overflow

The induction controls every remaining interpolation at once.
Consequently the interpolation constant is paid only on each
fresh source, never on the previously propagated field.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}
def Limited (R : Route N T n k) (j : ℕ) (x : R.Inputs) :=
  ∀ l : Fin R.J, j ≤ l.val → ‖x l‖ ≤ R.limit l

def StepControl (hA : A.Regular) (k : ℕ) (s C μ : ℝ) :=
  ∀ l ≤ k, (charts A hA l).AdjustedControl s C μ

theorem Limited.succ (h : R.Limited j x) : R.Limited (j+1) x :=
  fun l hl => h l (Nat.le_of_succ_le hl)

theorem limited_clean (hx : x ∉ R.overflow) (j : ℕ) : R.Limited j x :=
  fun i _ => (below_limit hx i).le

omit [NeZero N] [NeZero T] in
theorem StepControl.step (h : StepControl hA k s C μ) (hj : j < R.J) :
    (R.rule hA j).AdjustedControl s C μ := h _ (delta_le hj)

theorem StepControl.nonneg (h : StepControl hA k s C μ) : 0 ≤ C :=
  (h 0 (Nat.zero_le _)).nonneg

theorem StepControl.radius (h : StepControl hA k s C μ) : 0 < s :=
  (h 0 (Nat.zero_le _)).radius

theorem StepControl.rate (h : StepControl hA k s C μ) : 0 < μ :=
  (h 0 (Nat.zero_le _)).rate

theorem scaled_normal_le (hr : 0 < ρ) {z : R.Axes j → ℝ} (hz : ‖z‖ ≤ R.limit j) :
    ‖R.normalScale ρ j z‖ ≤ √ρ * R.limit j ^ 101 / R.side j := by
  change ‖√(R.variance ρ j) • z‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),R.sqrt_variance hr]
  apply (mul_le_mul_of_nonneg_left hz (by have := R.limit_pos j; positivity :
    0 ≤ √ρ / R.limit j ^ 100)).trans_eq
  rw [← R.limit_power]
  have := R.limit_pos j
  field_simp
  ring

theorem fresh_le (hr : 0 < ρ) (h : StepControl hA k s C μ) (hj : j < R.J)
    {z : R.Axes j → ℝ} (hz : ‖z‖ ≤ R.limit j) :
    ‖R.fresh hA ρ j z‖ ≤ C * √ρ * R.limit j ^ 101 := by
  let y := R.normalScale ρ j z
  have ht := (h.step hj).noise_le hA (charts_adequate A hA _) (R.microDepth j) y
  have hu := (insertStep_le (R := R) (j := j) _).trans
    (ht.trans (mul_le_mul_of_nonneg_left (scaled_normal_le hr hz) h.nonneg))
  change ‖R.side j • R.insertStep j ((R.rule hA j).noiseFirst _ _ (R.microDepth j) y)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (R.side_pos _)]
  apply (mul_le_mul_of_nonneg_left hu (R.side_pos _).le).trans_eq
  have := R.side_pos j
  field_simp
  ring

theorem geometric_slack (p : ℕ) (hp : p ≠ 0) {X Y : ℝ}
    (hy : 0 ≤ Y) (hx : 0 ≤ X) (hs : Y ≤ shrink * X) :
    Y^p ≤ shrink * X^p := by
  apply (pow_le_pow_left₀ hy hs p).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one shrink_pos.le shrink_lt.le hp)
    (pow_nonneg hx _)

theorem gaussian_size (hr : 0 < ρ) (h : StepControl hA k s C μ)
    (hB : 0 ≤ B) (hb : interpCost S * (C * √ρ) ≤ B * (1-shrink))
    (hj : j ≤ R.J) (hx : R.Limited j x) (i : ℕ) (hi : i ≤ j) :
    ‖R.propagate S i j (R.gaussianField hA ρ j x)‖ ≤ B * R.limit j ^ 101 := by
  induction hj using Nat.decreasingInduction generalizing i with
  | self =>
    rw [gaussian_initial,map_zero,norm_zero]
    exact mul_nonneg hB (pow_nonneg (R.limit_pos _).le _)
  | of_succ j hj ih =>
    rw [gaussian_step hA ρ hj,map_add,propagate_comp S hi (Nat.le_succ _) hj]
    apply (norm_add_le ..).trans
    have h₀ := geometric_slack 101 (by decide) (R.limit_pos _).le (R.limit_pos _).le (limit_step hj)
    have h₁ := (ih hx.succ i (hi.trans (Nat.le_succ _))).trans
      (mul_le_mul_of_nonneg_left h₀ hB)
    have h₂ := (propagate_le S i _).trans (mul_le_mul_of_nonneg_left
      (fresh_le hr h hj (hx ⟨j,hj⟩ le_rfl)) (interpCost_nonneg S))
    rw [← mul_assoc (interpCost S)] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg (R.limit_pos _).le _))
    exact (add_le_add h₁ h₃).trans_eq (by ring)

end KS.Tile.Route
