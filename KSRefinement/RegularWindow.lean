import KSRefinement.RegularEndpoint
import KSRefinement.InitialHistory

/-!
# Common cutoff estimates for the tile and shell arguments

The Wilson cost threshold is of order n^(-49/50). The two constants
allow any of the finite preliminary enlargements at the microscopic
level. At positive steps the trial region contains the Haar trial set.
-/

noncomputable section
namespace KS.Tile
open Real Chessboard Filter Topology

def cutoff (c x : ℝ) := c * scale x / x

variable {c b x δ d : ℝ}

theorem cutoff_pos (hc : 0 < c) (hx : 0 < x) : 0 < cutoff c x :=
  div_pos (mul_pos hc (rpow_pos_of_pos hx _)) hx

theorem cutoff_eq (c : ℝ) (hx : 0 < x) : cutoff c x = c * x^(-(49/50:ℝ)) := by
  rw [cutoff,scale,mul_div_assoc,← rpow_sub_one hx.ne']
  norm_num

theorem cutoff_small (c : ℝ) : Tendsto (cutoff c) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 49/50)).const_mul c
  rw [mul_zero] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ hx => (cutoff_eq _ hx).symm)

theorem cutoff_large (hc : 0 < c) (hx : 1 ≤ x) (hx' : 32/c < x) :
    32 / x^2 < cutoff c x := by
  have hp := zero_lt_one.trans_le hx
  have h : 32 < c * scale x * x := by
    have hh := (div_lt_iff₀ hc).mp hx'
    refine hh.trans_le ?_
    rw [mul_comm x]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le
      (one_le_rpow hx (by norm_num))) hp.le
  rw [cutoff,div_lt_div_iff₀ (by positivity) hp,sq,← mul_assoc]
  exact mul_lt_mul_of_pos_right h hp

theorem cutoff_window (hc : 0 < c) (b : ℝ) (hδ : 0 < δ) :
    ∃ y, ∀ x ≥ y, ∀ d, cutoff c x ≤ d → d ≤ cutoff b x →
      32 / x^2 < d ∧ 2*d ≤ δ^2 := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,eventually_gt_atTop (32/c),
    (cutoff_small b).eventually (gt_mem_nhds (by positivity : 0 < δ^2/2))]
    with x hx hx' ht
  intro d hd hd'
  exact ⟨(cutoff_large hc hx hx').trans_le hd,by linarith only [hd',ht]⟩

namespace Route
variable {N T n k : ℕ} [NeZero N] [NeZero T] (R : Route N T n k)

structure Window (c b : ℝ) (d : ℕ → ℝ) : Prop where
  positive : ∀ j, 0 < d j
  lower : ∀ j ≤ R.J, cutoff c (R.side j) ≤ d j
  upper : ∀ j ≤ R.J, d j ≤ cutoff b (R.side j)

def thresholds (c b : ℝ) (j : ℕ) := cutoff (if j = 0 then b else c) (R.side j)

omit [NeZero T] in
theorem window (hc : 0 < c) (hb : c ≤ b) :
    R.Window c b (R.thresholds c b) := by
  have he (j : ℕ) {u v : ℝ} (hu : u ≤ v) : cutoff u (R.side j) ≤ cutoff v (R.side j) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu
      (rpow_pos_of_pos (R.side_pos _) _).le) (R.side_pos _).le
  refine ⟨fun j => cutoff_pos (by split; exact hc.trans_le hb; exact hc) (R.side_pos j),
    fun j _ => he _ ?_,fun j _ => he _ ?_⟩ <;> split <;> first | exact hb | exact le_rfl

end Route
end KS.Tile
