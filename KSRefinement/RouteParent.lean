import KSRefinement.ReconstructionProducts
import KSRefinement.RouteWindow

/-!
# Physical units at the two ends of a single step

The parent assumption separates the Gaussian part and the rest of
the physical connection. It is used before multiplying by the parent
spacing to enter the chart.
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

omit [NeZero T] in
theorem scales (hj : j ≤ R.J) : ScalePair (R.limit R.J) (R.limit j) :=
  ⟨R.one_le_limit _,limit_mono hj le_rfl⟩

omit [NeZero T] in
theorem ratio_spacing (hj : j < R.J) :
    R.side j * R.spacing (j+1) ≤ (2:ℝ)^k := by
  rw [spacing,← div_eq_mul_inv,div_le_iff₀ (R.side_pos _)]
  exact (R.L (j+1)).side_le (R.stride j hj).1.le (delta_le hj)

structure Parent (R : Route N T n k) (j : ℕ) (B : ℝ) (v Z : R.Conn (j+1)) : Prop where
  cost : 0 ≤ B
  gaussian : ‖Z‖ ≤ B * R.limit (j+1)^101
  other : ‖v-Z‖ ≤ B * drift (R.limit R.J) (R.limit (j+1))

def parentCost (k : ℕ) (B : ℝ) := (2:ℝ)^k * (2*B)

theorem parentCost_nonneg (k : ℕ) (hb : 0 ≤ B) : 0 ≤ parentCost k B := by
  unfold parentCost
  positivity

theorem Parent.rescale (h : R.Parent j B v Z) (hj : j < R.J) :
    let K := parentCost k B
    let F := total (R.limit R.J) (R.limit j)
    let D := drift (R.limit R.J) (R.limit j)
    R.side j * ‖R.spacing (j+1) • v‖ ≤ K * F ∧
    R.side j * ‖R.spacing (j+1) • Z‖ ≤ K * F ∧
    R.side j * ‖R.spacing (j+1) • v - R.spacing (j+1) • Z‖ ≤ K * D := by
  intro K F D
  have H := scales (R := R) (j := j) hj.le
  have hB := h.cost
  have hm := limit_mono (R := R) (Nat.le_succ j) hj
  have hd : ‖v-Z‖ ≤ B*D := h.other.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (R.limit_pos _).le hm _)) hB)
  have hz : ‖Z‖ ≤ B*F := h.gaussian.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (R.limit_pos _).le hm _).trans
      (le_add_of_nonneg_left (pow_nonneg (R.limit_pos _).le 160))) hB)
  have hv : ‖v‖ ≤ 2*B*F := by
    have he : ‖v‖ ≤ ‖v-Z‖ + ‖Z‖ := by simpa using norm_add_le (v-Z) Z
    have hd' := hd.trans (mul_le_mul_of_nonneg_left H.drift_le hB)
    linarith only [he,hd',hz]
  have hr {u : R.Conn (j+1)} {Y : ℝ} (hy : ‖u‖ ≤ 2*B*Y) :
      R.side j * ‖R.spacing (j+1) • u‖ ≤ K * Y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (R.spacing_pos _),← mul_assoc]
    exact (mul_le_mul (ratio_spacing hj) hy (norm_nonneg _) (by positivity)).trans_eq
      (by unfold K parentCost; ring)
  rw [← smul_sub]
  exact ⟨hr hv,hr (hz.trans (by linarith only [hz,norm_nonneg Z])),
    hr (hd.trans (by linarith only [hd,norm_nonneg (v-Z)]))⟩

def Coupled (R : Route N T n k) (L ρ : ℝ) (j : ℕ)
    (v : R.Conn (j+1)) (z w : R.Axes j → ℝ) :=
  ‖w - R.normalScale ρ j z‖ ≤
    L * (3 * ‖R.spacing (j+1) • v‖ + R.variance ρ j ^ (49/100:ℝ)) * R.variance ρ j

def slipCost (k : ℕ) (B L ρ : ℝ) :=
  L * (6 * parentCost k B + ρ^(49/100:ℝ)) * ρ

theorem slipCost_nonneg (k : ℕ) (hb : 0 ≤ B) (hl : 0 ≤ L) (hr : 0 < ρ) :
    0 ≤ slipCost k B L ρ := by
  have := parentCost_nonneg k hb
  unfold slipCost
  positivity

theorem Parent.coupling (h : R.Parent j B v Z) (hj : j < R.J) (hl : 0 ≤ L)
    (hr : 0 < ρ) (hc : R.Coupled L ρ j v z w) :
    R.side j * ‖w - R.normalScale ρ j z‖ ≤
      slipCost k B L ρ * slip (R.limit R.J) (R.limit j) := by
  have H := scales (R := R) (j := j) hj.le
  let F := slip (R.limit R.J) (R.limit j)
  let K := parentCost k B
  have hk := parentCost_nonneg k h.cost
  have hs := R.side_pos j
  have hv : ‖R.spacing (j+1) • v‖ ≤ K * (2 * F) := by
    have hh := H.angle_slip
    rw [R.limit_power] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_left hh hk)
    rw [← mul_div_assoc,le_div_iff₀ hs,mul_comm _ (R.side j)]
    exact (h.rescale hj).1
  have ht : R.variance ρ j ^ (49/100:ℝ) ≤ ρ^(49/100:ℝ) * F := by
    rw [R.variance_power hr]
    unfold F slip
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ H.initial)) (pow_nonneg H.pos.le _)
  apply (mul_le_mul_of_nonneg_left hc hs.le).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3)) ht) hl)
        (by rw [R.variance_eq]; exact mul_nonneg hr.le (R.spacing_pos _).le)) hs.le).trans_eq
  rw [R.variance_eq,spacing]
  unfold slipCost
  change _ = L * (6 * K + _) * ρ * F
  field_simp
  ring

end KS.Tile.Route
