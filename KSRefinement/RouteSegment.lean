import KSRefinement.RouteBudget

/-!
# Induction on partially reconstructed paths

Only draws already used in the reverse traversal are constrained.
The smallness argument is deterministic and therefore remains valid
if the unused coordinates of the normal vector change.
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
variable {d : ℝ} {u : R.Fields}
variable {b : Budget hA k ρ L D}

structure Segment (R : Route N T n k) (hA : A.Regular) (ρ L D : ℝ)
    (j : ℕ) (u : R.Fields) (x : R.Inputs) : Prop where
  start : ‖u R.J‖ ≤ D * R.limit R.J ^ 160
  limited : R.Limited j x
  step : ∀ l, ∀ hl : l < R.J, j ≤ l → ∃ w : R.Axes l → ℝ,
    R.Coupled L ρ l (u (l+1)) (x ⟨l,hl⟩) w ∧ u l = R.successor hA l (u (l+1)) w

theorem Segment.tail (a : R.Segment hA ρ L D j u x) (hi : j ≤ i) :
    R.Segment hA ρ L D i u x :=
  ⟨a.start,fun l hl => a.limited l (hi.trans hl),fun l hl h => a.step l hl (hi.trans h)⟩

def Stable (R : Route N T n k) (b : Budget hA k ρ L D)
    (j : ℕ) (u : R.Fields) (x : R.Inputs) :=
  ∀ i ≤ j, ‖R.propagate S i j (u j - R.gaussianField hA ρ j x)‖ +
    reserve (R.limit R.J) (R.limit j) ≤ b.B * drift (R.limit R.J) (R.limit j)

theorem Stable.parent (h : R.Stable b (j+1) u x)
    (hj : j < R.J) (hx : R.Limited (j+1) x) :
    R.Parent j b.B (u (j+1)) (R.gaussianField hA ρ (j+1) x) := by
  have hG := gaussian_size b.positive b.control b.nonneg b.draw hj hx (j+1) le_rfl
  have hD := h (j+1) le_rfl
  rw [propagate_same] at hG hD
  exact ⟨b.nonneg,hG,le_of_add_le_of_nonneg_left hD
    (div_nonneg (pow_nonneg (R.limit_pos _).le _) (R.limit_pos _).le)⟩

theorem Segment.stable_start (a : R.Segment hA ρ L D R.J u x) (b : Budget hA k ρ L D) :
    R.Stable b R.J u x := by
  intro i _
  rw [gaussian_initial,sub_zero]
  have hi := (propagate_le S i _).trans
    (mul_le_mul_of_nonneg_left a.start (interpCost_nonneg S))
  rw [← mul_assoc] at hi
  exact (add_le_add hi le_rfl).trans (initial_reserve (R.limit_pos _) b.start b.nonneg)

theorem Stable.step (h : R.Stable b (j+1) u x)
    (hj : j < R.J)
    (he : ‖u j - (R.propagate S j (j+1) (u (j+1)) + R.fresh hA ρ j (x ⟨j,hj⟩))‖ ≤
      driftCost N k b.C b.μ b.input * ScalePair.price (R.limit R.J) (R.limit j))
    (hb : b.Ready R) :
    R.Stable b j u x := by
  intro i hi
  have hh := h i (hi.trans (Nat.le_succ _))
  have hc := (propagate_le S i _).trans
    (mul_le_mul_of_nonneg_left he (interpCost_nonneg S))
  rw [← mul_assoc] at hc
  let Y := R.gaussianField hA ρ (j+1) x
  let e := u j - (R.propagate S j (j+1) (u (j+1)) + R.fresh hA ρ j (x ⟨j,hj⟩))
  have heq : u j - R.gaussianField hA ρ j x = R.propagate S j (j+1) (u (j+1) - Y) + e := by
    rw [gaussian_step hA ρ hj,map_sub]
    unfold Y e
    abel
  rw [heq,map_add,propagate_comp S hi (Nat.le_succ _) hj]
  have hd := drift_stability (scales hj.le) (R.limit_pos _) (limit_step hj) b.one hb.absorb
  have ht := (norm_add_le (R.propagate S i (j+1) (u (j+1)-Y)) (R.propagate S i j e)).trans
    (add_le_add le_rfl hc)
  apply (add_le_add ht le_rfl).trans
  unfold Y
  unfold Budget.loss at hd
  linarith only [hh,hd]

theorem Segment.stable (a : R.Segment hA ρ L D j u x) (hj : j ≤ R.J) (hb : b.Ready R) :
    R.Stable b j u x := by
  induction hj using Nat.decreasingInduction with
  | self => exact a.stable_start b
  | of_succ j hj ih =>
    have h := ih (a.tail (Nat.le_succ _))
    obtain ⟨w,hw,he⟩ := a.step j hj le_rfl
    have ha := (h.parent hj a.limited.succ).joint hj b.cost b.positive
      (a.limited ⟨j,hj⟩ le_rfl) hw
    apply h.step hj _ hb
    rw [he]
    exact ha.drift_step hj b.control hb.chart

end KS.Tile.Route
