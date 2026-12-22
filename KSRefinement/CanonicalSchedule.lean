import KSRefinement.StoppedComparison
import KSRefinement.TileSchedule

/-!
# The retained cutoffs on the canonical route

A shorter first group uses the enlarged threshold at the microscopic
level only. A route of length zero has the standard terminal support.
-/

noncomputable section
namespace KS.Tile

def width (N i : ℕ) (c : ℝ) := cutoff c ((N*2^i:ℕ):ℝ)

namespace Route
variable {N T n k i j : ℕ} {c b : ℝ} (R : Route N T n k)

def FullAfterFirst : Prop :=
  ∀ j, 0 < j → j+1 ≤ R.J → (R.L j).i = (R.L (j+1)).i + k

theorem canonical_full (N T : ℕ) (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k) :
    (canonical N T hi hi' hk).FullAfterFirst := by
  intro j hj hj'
  change j+1 ≤ depth n i hk at hj'
  change atStep n i hk j = atStep n i hk (j+1) + k
  rw [atStep,atStep,ite_eq_right hj.ne',ite_eq_right (Nat.succ_ne_zero _),
    show depth n i hk-j = depth n i hk-(j+1)+1 by omega,mul_add,mul_one,add_assoc]

def firstFactor (c b : ℝ) :=
  if 0 < R.J ∧ n < (R.L 1).i + k then b else c

def cuts (c b : ℝ) := R.thresholds c (R.firstFactor c b)

theorem cuts_zero (c b : ℝ) : R.cuts c b 0 = width N n (R.firstFactor c b) := by
  simp only [cuts,thresholds,ite_true,side,Layout.side,R.start,width]

theorem cuts_pos (c b : ℝ) (hj : 0 < j) : R.cuts c b j = width N (R.L j).i c := by
  rw [cuts,thresholds,ite_eq_right hj.ne']
  rfl

theorem cuts_last (c b : ℝ) : R.cuts c b R.J = width N (R.L R.J).i c := by
  rcases Nat.eq_zero_or_pos R.J with h|h
  · simp only [h,R.cuts_zero,R.start,firstFactor,lt_self_iff_false,false_and,ite_false]
  exact R.cuts_pos c b h

theorem factor (c b : ℝ) : R.firstFactor c b = c ∨ R.firstFactor c b = b := by
  unfold firstFactor
  split <;> simp

theorem full_cut (c b : ℝ) (he : (R.L j).i = (R.L (j+1)).i+k) :
    R.cuts c b j = width N (R.L j).i c := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · rw [R.start] at he
    rw [cuts_zero,R.start,firstFactor,ite_eq_right (fun h => (ne_of_lt h.2) he)]
  exact R.cuts_pos c b hj

theorem short_cut (c b : ℝ) (hj : j+1 ≤ R.J)
    (he : (R.L j).i < (R.L (j+1)).i+k) (hf : R.FullAfterFirst) :
    (R.L j).i = n ∧ R.cuts c b j = width N n b := by
  have hz : j = 0 := by
    by_contra! h
    exact (ne_of_lt he) (hf j (by omega) hj)
  subst j
  rw [R.start] at he
  rw [R.start,cuts_zero,firstFactor,ite_eq_left ⟨by omega,he⟩]
  exact ⟨rfl,rfl⟩

variable [NeZero N]

theorem cuts_window (hc : 0 < c) (hb : c ≤ b) : R.Window c b (R.cuts c b) := by
  have h₁ : c ≤ R.firstFactor c b := by unfold firstFactor; split <;> first | exact hb | exact le_rfl
  have h₂ : R.firstFactor c b ≤ b := by unfold firstFactor; split <;> first | exact hb | exact le_rfl
  have h := R.window hc h₁
  refine ⟨h.positive,h.lower,fun j hj => (h.upper j hj).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
    (Real.rpow_pos_of_pos (R.side_pos _) _).le) (R.side_pos _).le

end Route
end KS.Tile
