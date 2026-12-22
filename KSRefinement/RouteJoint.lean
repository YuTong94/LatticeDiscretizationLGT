import KSRefinement.RouteParent

/-!
# Comparison of the actual input and its Gaussian part

All four inequalities are scaled by the fine inverse spacing.
The difference estimate uses the slower growth of the non-Gaussian
field, while the second coordinate has a stronger coupling bound.
-/
noncomputable section
set_option maxRecDepth 4096
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}

open ScalePair
variable {v Z : R.Conn (j+1)} {w z : R.Axes j → ℝ}

def inputCost (k : ℕ) (B L ρ : ℝ) :=
  parentCost k B + √ρ + slipCost k B L ρ

theorem inputCost_nonneg (k : ℕ) (hb : 0 ≤ B) (hl : 0 ≤ L) (hr : 0 < ρ) :
    0 ≤ inputCost k B L ρ :=
  add_nonneg (add_nonneg (parentCost_nonneg k hb) (sqrt_nonneg _)) (slipCost_nonneg k hb hl hr)

structure JointSize (R : Route N T n k) (j : ℕ) (K : ℝ) (p q : R.Pair j) : Prop where
  nonneg : 0 ≤ K
  actual : R.side j * ‖p‖ ≤ K * total (R.limit R.J) (R.limit j)
  proposed : R.side j * ‖q‖ ≤ K * total (R.limit R.J) (R.limit j)
  difference : R.side j * ‖p-q‖ ≤ K * drift (R.limit R.J) (R.limit j)
  noise : R.side j * ‖p.2-q.2‖ ≤ K * slip (R.limit R.J) (R.limit j)

theorem Parent.joint (h : R.Parent j B v Z) (hj : j < R.J) (hl : 0 ≤ L) (hr : 0 < ρ)
    (hz : ‖z‖ ≤ R.limit j) (hc : R.Coupled L ρ j v z w) :
    R.JointSize j (inputCost k B L ρ) (R.incoming j v w)
      (R.incoming j Z (R.normalScale ρ j z)) := by
  let K := inputCost k B L ρ
  let F := total (R.limit R.J) (R.limit j)
  let D := drift (R.limit R.J) (R.limit j)
  let a := parentCost k B
  let b := slipCost k B L ρ
  let y := R.normalScale ρ j z
  have ha : 0 ≤ a := parentCost_nonneg _ h.cost
  have hb : 0 ≤ b := slipCost_nonneg _ h.cost hl hr
  have hs := R.side_pos j
  have H := scales (R := R) (j := j) hj.le
  have hk : K = a + √ρ + b := rfl
  have h₁ : a ≤ K := by rw [hk]; linarith [sqrt_nonneg ρ]
  have h₂ : √ρ+b ≤ K := by rw [hk]; linarith
  have h₃ : b ≤ K := (le_add_of_nonneg_left (sqrt_nonneg _)).trans h₂
  obtain ⟨hv,hZ,hd⟩ := h.rescale hj
  have hx : R.side j * ‖y‖ ≤ √ρ * F := by
    rw [mul_comm]
    exact ((le_div_iff₀ hs).mp (scaled_normal_le hr hz)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg H.start.le _))
        (sqrt_nonneg _))
  have he := h.coupling hj hl hr hc
  have he' : R.side j * ‖w-y‖ ≤ b * D :=
    he.trans (mul_le_mul_of_nonneg_left H.slip_drift hb)
  have hw : R.side j * ‖w‖ ≤ K * F := by
    have hn : ‖w‖ ≤ ‖w-y‖ + ‖y‖ := by simpa using norm_add_le (w-y) y
    apply (mul_le_mul_of_nonneg_left hn hs.le).trans
    rw [mul_add]
    have hh := he'.trans (mul_le_mul_of_nonneg_left H.drift_le hb)
    apply (add_le_add hh hx).trans
    rw [← add_mul,add_comm b]
    exact mul_le_mul_of_nonneg_right h₂ H.total_pos.le
  refine ⟨inputCost_nonneg _ h.cost hl hr,?_,?_,?_,?_⟩
  · rw [Prod.norm_def,mul_max_of_nonneg _ _ hs.le]
    exact max_le (hv.trans (mul_le_mul_of_nonneg_right h₁ H.total_pos.le)) hw
  · rw [Prod.norm_def,mul_max_of_nonneg _ _ hs.le]
    exact max_le (hZ.trans (mul_le_mul_of_nonneg_right h₁ H.total_pos.le))
      (hx.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hb).trans h₂) H.total_pos.le))
  · rw [Prod.norm_def,mul_max_of_nonneg _ _ hs.le]
    exact max_le (hd.trans (mul_le_mul_of_nonneg_right h₁ H.drift_pos.le))
      (he'.trans (mul_le_mul_of_nonneg_right h₃ H.drift_pos.le))
  exact he.trans (mul_le_mul_of_nonneg_right h₃ H.slip_pos.le)

theorem scaled_small {U X d K t : ℝ} (h : ScalePair U X) (hk : 0 ≤ K) (ht : 0 < t)
    (hu : 2*K/t < U) (hd : X^200*d ≤ K * total U X) : d < t := by
  have hx := h.pos
  have he : d ≤ K * (total U X / X^200) := by
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos hx _),mul_comm]
    exact hd
  apply (he.trans (mul_le_mul_of_nonneg_left h.angle_le hk)).trans_lt
  rw [← mul_div_assoc,div_lt_iff₀ h.start,mul_comm]
  exact ((div_lt_iff₀ ht).mp hu).trans_eq (mul_comm ..)

end KS.Tile.Route
