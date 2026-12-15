import KSRefinement.GaussianSize

/-!
# A comparison radius uniform in the admissible periods

A sub-box of the time period is always available, even if the base
time period is one. The finite-volume term after the physical rescaling
is bounded by a constant times the fine spacing.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}

def compareRadiusFactor (N k : ℕ) := (4*(N:ℝ)*2^k)⁻¹
def compareRadiusCost (N k : ℕ) (μ : ℝ) := 2 / (μ * compareRadiusFactor N k)^2

theorem compareRadiusFactor_pos (N k : ℕ) [NeZero N] : 0 < compareRadiusFactor N k := by
  unfold compareRadiusFactor
  have := NeZero.pos N
  positivity

theorem compareRadiusCost_nonneg (N k : ℕ) (μ : ℝ) : 0 ≤ compareRadiusCost N k μ := by
  unfold compareRadiusCost
  positivity

def compareRadius (R : Route N T n k) (j : ℕ) := compareRadiusFactor N k * R.side j

omit [NeZero T] in
theorem compareRadius_pos (R : Route N T n k) (j : ℕ) : 0 < R.compareRadius j :=
  mul_pos (compareRadiusFactor_pos N k) (R.side_pos j)

theorem compareRadius_fits (hj : j < R.J) :
    Box.Fits (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i) (R.compareRadius j) := by
  have h := (R.L (j+1)).side_le (R.stride j hj).1.le (delta_le hj)
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let i := (R.L (j+1)).i
  have hu : R.compareRadius j ≤ (2:ℝ)^i / 4 := by
    unfold compareRadius compareRadiusFactor
    rw [← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
    change R.side j ≤ (2:ℝ)^k * ((N*2^i:ℕ):ℝ) at h
    push_cast at h
    linarith only [h]
  have hh (M : ℕ) [NeZero M] : 2 * R.compareRadius j < ((M*2^i:ℕ):ℝ) := by
    have hm : (1:ℝ) ≤ M := by exact_mod_cast NeZero.pos M
    push_cast
    exact lt_of_lt_of_le (by linarith only [hu,show 0 < (2:ℝ)^i by positivity])
      (le_mul_of_one_le_left (by positivity) hm)
  exact ⟨hh N,hh T⟩

omit [NeZero T] in
theorem compareRadius_decay (R : Route N T n k) (j : ℕ) (hm : 0 < μ) :
    R.side j * exp (-μ * R.compareRadius j) ≤ compareRadiusCost N k μ / R.side j := by
  have hx := R.side_pos j
  have ht := compareRadiusFactor_pos N k
  let t := μ * compareRadiusFactor N k
  have hp : 0 < t := mul_pos hm ht
  have he := Real.quadratic_le_exp_of_nonneg (mul_pos hp hx).le
  have h : (t*R.side j)^2 ≤ 2 * exp (t*R.side j) := by linarith [mul_pos hp hx]
  rw [compareRadius,neg_mul,← mul_assoc,exp_neg,← div_eq_mul_inv,compareRadiusCost]
  change R.side j / exp (t*R.side j) ≤ 2 / t^2 / R.side j
  field_simp
  rw [div_le_div_iff₀ (exp_pos _) (mul_pos (pow_pos hp _) hx)]
  nlinarith only [h]

end KS.Tile.Route
