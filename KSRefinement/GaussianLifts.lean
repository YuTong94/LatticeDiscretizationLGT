import KSRefinement.ShiftedRows
import KSRefinement.ColorRows
import KSRefinement.RootedJets

/-!
# From the unrooted Gaussian estimates to the Taylor recursion

The data concern scalar, untranslated links on the infinite cover.
Tree coordinates, color, descendant sums, and every product estimate
are generated here. The parameter a can include the two microscopic
cutoffs and the label of the outer refinement.
-/

noncomputable section
namespace KS.Cover
open Rooted

structure GaussianLifts (ι : Type) (s : ℕ) (α C : ℝ) where
  grouping : 2 ≤ s
  constant : 0 ≤ C
  P : ι → ℕ → ℕ → Edge → Edge → ℝ
  gauge : ∀ a m d, GaugeRows (P a m d)
  translate : ∀ a m d, Covariant (s^(d+1)) (P a m d)
  bounded : ∀ a m j, ∃ B : ℝ, 0 ≤ B ∧ ∀ e, |P a m 0 e j| ≤ B
  gradients : ∀ a m d, Differences α C (s^(d+1)) (P a m d)
  compose : ∀ a m d i j,
    HasSum (fun e => P a m d i e * P a (m+(d+1)) 0 e j) (P a m (d+1) i j)

namespace GaussianLifts

variable {ι : Type} {s : ℕ} {α C μ : ℝ} (G : GaussianLifts ι s α C)

def scalar (a : ι) (m d : ℕ) (w : Fin (d+1) → Child s) :=
  rooted (move (box (d+1) w) (G.P a m d))

theorem constant_nonneg (μ α : ℝ) : 0 ≤ treeConstant α μ := by
  unfold treeConstant
  have := volume_nonneg (α-μ)
  positivity

theorem scale (hs : 2 ≤ s) (d : ℕ) : 2 ≤ s^(d+1) :=
  hs.trans (Nat.le_self_pow (by omega) s)

theorem estimate (hm : 0 < μ) (hg : μ < α) (a : ι) (m d : ℕ)
    (w : Fin (d+1) → Child s) :
    LiftBound edgeRadius μ ((s:ℝ)^(d+1)) (treeConstant α μ * C) (G.scalar a m d w) := by
  rw [← Nat.cast_pow]
  exact tree_bound (scale G.grouping _) ((G.gradients a m d).move _) G.constant hm hg

theorem extend (hm : 0 < μ) (hg : μ < α) (a : ι) (m d : ℕ) (w : Fin (d+1) → Child s)
    (c : Child s) (i j : Edge) :
    HasSum (fun e => G.scalar a m d w i e * G.scalar a (m+(d+1)) 0 (fun _ => c) e j)
      (G.scalar a m (d+1) (Fin.cons c w) i j) := by
  refine tree_compose (G.estimate hm hg a m d w) ((G.gauge a m d).move _) ?_
    (move_compose (G.translate a m d) (G.compose a m d) w c) i j
  intro f
  obtain ⟨B,hb,h⟩ := G.bounded a (m+(d+1)) f
  exact ⟨B,hb,fun _ => h _⟩

def hierarchy (hm : 0 < μ) (hg : μ < α) :
    Hierarchy ι (Child s) Component Cover.radius μ (s:ℝ) (treeConstant α μ * C) where
  grouping := by exact_mod_cast G.grouping
  decay := hm
  constant := mul_nonneg (constant_nonneg _ _) G.constant
  count := by rw [child_card,Nat.cast_pow]
  lift a m d w := color (G.scalar a m d w)
  estimate a m d w := color_bound (G.estimate hm hg a m d w)
  extend a m d w c := color_compose (G.extend hm hg a m d w c)

theorem rooted_sub (P Q : Edge → Edge → ℝ) :
    rooted (P - Q) = rooted P - rooted Q := by
  funext i j
  exact congrFun (tree_sub (fun e => P e j) (fun e => Q e j)) i

variable (H : GaussianLifts (ι × Bool) s α C)

/-- The two families differ in one step. This tests only the unrooted
first differences of the scalar matrices. -/
def Close : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ a m, Differences α (K * (rate s)^m) (s^(0+1:ℕ))
    (H.P (a,false) m 0 - H.P (a,true) m 0)

theorem compared (hm : 0 < μ) (hg : μ < α) (h : H.Close) :
    (H.hierarchy hm hg).Compared := by
  obtain ⟨K,hk,hd⟩ := h
  have hs : 0 < (s:ℝ) := by exact_mod_cast (zero_lt_two.trans_le H.grouping)
  have hp : 0 ≤ rate s := Real.rpow_nonneg hs.le _
  refine ⟨treeConstant α μ * K,mul_nonneg (constant_nonneg _ _) hk,fun a m c => ?_⟩
  have he := tree_bound (scale H.grouping 0)
    ((hd a m).move (box 1 (fun _ => c))) (by positivity) hm hg
  rw [← mul_assoc,Nat.cast_pow] at he
  dsimp only [hierarchy]
  rw [← color_sub]
  apply color_bound
  unfold scalar
  rw [← rooted_sub]
  exact he

/-- No estimates on ordered products or on diagonal differences need
to be supplied to use the two-cutoff induction. -/
theorem uniform (hm : 0 < μ) (hg : μ < α) (h : H.Close)
    (R : Recursion (H.hierarchy hm hg)) :
    ∃ A : ℝ, 0 < A ∧ ∀ d i n,
      ‖R.x d (i,false) n - R.x d (i,true) n‖ ≤ A * (rate s)^n :=
  R.uniform (H.compared hm hg h)

end GaussianLifts
end KS.Cover
