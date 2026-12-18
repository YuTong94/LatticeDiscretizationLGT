import KSRefinement.ChartMultiplier

/-!
# The nonlinear constrained equations at the classical minimum

The displacement and the multiplier are measured in supremum norm.
A common constant works for every pair of periods, incoming ratio and
coarse field of sufficiently small curvature.
-/
noncomputable section
namespace KS
open Axial Grid Block Flat Decay
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

namespace Flat

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule} {A : Interaction S}
  {B : Links} {r s g η C : ℝ} {x : Source N T k → ℝ}

def MultiplierEquation (A : Interaction S) (m : ℕ) (B : Links) (z : Source N T k → ℝ)
    (p : Target N T → ℝ) : Prop :=
  gradVec (freeEnergy A m 0 B) z = (hardMatrix N T k B z)ᵀ *ᵥ p

theorem HardChart.stationary (h : HardChart N T k B r g η C) (hA : A.Regular) (m : ℕ)
    (hd : HasFDerivAt (hardSolve N T k B s)
      (Matrix.toLin' (solutionMatrix N T k B s x)).toContinuousLinearMap x)
    (hz : ‖hardSolve N T k B s x‖ < 1/3) (hr : ‖hardSolve N T k B s x‖ ≤ r)
    (hk : flatProjection (baseMatrix N T k B) *ᵥ x = 0)
    (hs : gradVec (constrainedEnergy A m 0 B s) x = 0) :
    ∃ p : Target N T → ℝ,
      ‖p‖ ≤ C*(2*‖gradVec (freeEnergy A m 0 B) (hardSolve N T k B s x)‖) ∧
      MultiplierEquation A m B (hardSolve N T k B s x) p := by
  have hf := (freeEnergy_smooth A hA m 1 (by norm_num : |(0:ℝ)| ≤ 1) B hz).differentiableAt
    (by simp)
  unfold constrainedEnergy at hs
  rw [gradVec_add (hf.comp x hd.differentiableAt)
    ((normalEnergy_smooth _ 1).differentiable (by simp) _),gradVec_comp hf hd,
    gradVec_normal (L := baseMatrix N T k B) h.chart.right,hk,add_zero] at hs
  exact h.multiplier hr hs

structure Equilibrium (A : Interaction S) (m : ℕ) (B : Links) (z : Source N T k → ℝ)
    (p : Target N T → ℝ) (b : ℝ) : Prop where
  size : ‖z‖ ≤ b
  multiplier : ‖p‖ ≤ b
  feasible : Binary.raw^[k] (background N T k B z) = B
  stationary : MultiplierEquation A m B z p

end Flat

namespace Tile.ShellChart
variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule} {A : Interaction S}
    (Q : ShellChart A k)

def minFree (m : ℕ) (U : SpaceTime N T) :=
  hardSolve N T k (coarseField (readB U)) Q.d.r (Q.center m U)

theorem multiplier (hA : A.Regular) (m : ℕ) {U : SpaceTime N T} (hu : Q.near U) :
    ‖Q.minFree m U‖ < 1/3 ∧
    ∃ p : Target N T → ℝ,
      ‖p‖ ≤ Q.R.C*(2*‖gradVec (freeEnergy A m 0 (coarseField (readB U))) (Q.minFree m U)‖) ∧
      MultiplierEquation A m (coarseField (readB U)) (Q.minFree m U) p := by
  have hc : 2*(Q.P.σ^2/2) ≤ Q.P.σ^2 := by linarith
  have hB := Q.retained hu
  have hv := Q.center_control hu m
  have hh := Q.R.valid.localChart (Q.P.top.toSliceBounds.output hc) hB
  have hy : ‖Q.center m U - Q.center m U‖ < 2*Q.d.inverse*Q.P.u := by
    rw [sub_self,norm_zero]
    exact mul_pos (mul_pos zero_lt_two Q.d.inverse_pos) Q.P.cutoff
  have hx := Q.P.top.free_size hv hy.le
  have hd := (Q.P.top.derivative hc hB hv hy).1
  have hz := hx.trans_le (min_le_right ..)
  exact ⟨hz,hh.stationary hA m hd hz
    ((hx.le.trans (min_le_left ..)).trans Q.R.valid.size.outer)
    hv.1.kernel hv.1.minimum.stationary⟩

theorem equilibrium (hA : A.Regular) :
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ m, ∀ U : SpaceTime N T, ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ ε → Axial.Regular δ (lift U) →
      ∃ p : Target N T → ℝ,
        Equilibrium A m (coarseField (readB U)) (Q.minFree m U) p (D*δ) := by
  obtain ⟨F,hf,h⟩ := free_gradient A hA k
  let E := 2*Q.d.C*(Q.d.L+originCost k)
  have he : 0 ≤ E := by
    have := Q.d.bound
    have := Q.d.size
    have := originCost_nonneg k
    unfold E
    positivity
  have hp := Q.R.positive.2.1
  refine ⟨max (1+E) (Q.R.C*(2*(F*(1+E)))),min (Q.P.σ/2) (1/13),
    lt_of_lt_of_le (by positivity) (le_max_left ..),lt_min (half_pos Q.P.small) (by norm_num),?_⟩
  intro N T _ _ m U δ hd hδ hu
  have hn : Q.near U := hu.weaken (hδ.trans (min_le_left ..))
  have hσ : δ ≤ Q.P.σ := (hδ.trans (min_le_left ..)).trans (half_le_self Q.P.small.le)
  have hv := Q.center_valid m hd (hσ.trans Q.P.top.tolerance) hu
  have hB : Axial.Regular δ (coarseField (readB U)) := by
    rw [coarseField,readB,(Torus.chart _ _).pack_read]
    exact hu
  obtain ⟨hz,p,hp',hs⟩ := Q.multiplier hA m hn
  have hw : ‖Q.minFree m U‖ ≤ E*δ := hv.1.free_size Q.d.bound.le
  have hx := SliceBounds.nearby hv (y := Q.center m U) (by
    rw [sub_self,norm_zero]
    exact (norm_nonneg _).trans hv.1.minimum.interior.le)
  refine ⟨p,hw.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left zero_le_one).trans (le_max_left ..)) hd),
    hp'.trans ?_,hx.exact,hs⟩
  have hg := h N T _ m (by norm_num : |(0:ℝ)| ≤ 1) hd (hδ.trans (min_le_right ..)) hB _ hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hd)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hw δ) hf)) zero_le_two) hp.le).trans_eq
      (by ring)

end Tile.ShellChart
end KS
