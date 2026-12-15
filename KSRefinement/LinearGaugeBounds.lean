import KSRefinement.PrimitiveGrowth
import KSRefinement.AngularRead

/-!
# Uniform control of the periodic linear gauge

The estimates permit the full weighted row at any rate strictly
below the decay rate of the slab kernel.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real Cover
variable {i : ℕ} {p q : ChartData N T k}
open Stencil Finset
variable {M : ℕ} {μ c C : ℝ} {v : Target N T → ℝ}

theorem linearGauge_form (hc : 0 < c) (hM : 0 < M) (k : ℕ) (x : Site) (d : Fin 3) :
    Form (Target N T) (fun v => linearGauge M k c v x d) :=
  (liftPotential_rows k x).plug (angular_form hc hM (by positivity) d)

theorem linearGauge_map (hc : 0 < c) (hM : 0 < M) (k : ℕ) (x : Site) :
    ∃ L : (Target N T → ℝ) →L[ℝ] Color, ∀ v, L v = linearGauge M k c v x := by
  let F : (Target N T → ℝ) →ₗ[ℝ] Color :=
    { toFun := fun v => linearGauge M k c v x
      map_add' := fun v w => funext fun d => (linearGauge_form hc hM k x d).plus v w
      map_smul' := fun t v => funext fun d => (linearGauge_form hc hM k x d).scale t v }
  exact ⟨F.toContinuousLinearMap,fun _ => rfl⟩

structure GaugeControl (k : ℕ) (c μ C : ℝ) : Prop where
  nonneg : 0 ≤ C
  size : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ M, 0 < M → ∀ (v : Target N T → ℝ) (x : Site),
    ‖linearGauge M k c v x‖ ≤ C * ‖v‖
  rows : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ M, 0 < M → ∀ (x : Site) (d : Fin 3),
    ∑ i, exp (μ * dist (anchorPos N T k x) (coarsePos N T i)) *
      |linearGauge M k c (Flat.unit i) x d| ≤ C

theorem gauge_control (hc : 0 < c) (k : ℕ) (hμ : 0 ≤ μ) (hg : μ < Slab.decayRate c) :
    ∃ C, GaugeControl k c μ C := by
  obtain ⟨D,hd,hh⟩ := liftPotential_weight k μ
  let C := Block.growthCost μ c * D
  have hc' := mul_nonneg (Block.growthCost_nonneg hc μ) hd
  have hh' {N T M : ℕ} [NeZero N] [NeZero T] (hM : 0 < M) (x : Site) (d : Fin 3)
      {v : Target N T → ℝ} {L : ℝ} (hl : 0 ≤ L)
      (hv : ControlledAt μ L (anchorPos N T k x) v) :
      |linearGauge M k c v x d| ≤ C * L := by
    unfold C
    rw [mul_right_comm]
    exact hh x _ _ (mul_nonneg (Block.growthCost_nonneg hc μ) hl)
      (angular_cell_test hc hM (by positivity) hμ hg hl (x := x) hv d)
  refine ⟨C,hc',?_,?_⟩
  · intro N T _ _ M hM v x
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc' (norm_nonneg v))).mpr fun d => ?_
    rw [Real.norm_eq_abs]
    refine hh' hM x d (norm_nonneg v) ?_
    intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v i).trans (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp_iff.mpr (mul_nonneg hμ dist_nonneg)))
  intro N T _ _ M hM x d
  apply (linearGauge_form hc hM k x d).test (fun i => (exp_pos _).le)
  intro v hv
  simpa only [mul_one] using hh' hM x d zero_le_one (v := v)
    (by simpa only [ControlledAt,one_mul] using hv)

end KS.Tile.ShellChart
