import KSRefinement.AngularGrid
import KSRefinement.PreliminaryRadius

/-!
# Uniform choice of a full group for the linear curvature estimate

A fixed conversion factor can accommodate, for example, the passage
between coordinatewise bounds and Euclidean norms on three colors.
-/
noncomputable section
namespace KS.Flat
open Tile Filter
open scoped Classical Matrix

variable {N T M : ℕ} {c K D : ℝ}

def gaussLift (M k : ℕ) (c : ℝ) (A : Target N T → ℝ) : Source N T k → ℝ :=
  channels (gaussUp M k c) A

def baseCurl (A : Target N T → ℝ) : Colored (Plaquette N T) → ℝ :=
  channels gridCurl A

theorem linear_grouping (hc : 0 < c) (hd : 0 < D) :
    ∀ᶠ k : ℕ in atTop, Block.curlCost c * ((2:ℝ)^k)^(-2:ℝ) * D * chordLoss k ≤ 1 := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (Block.curlCost c * D))
  filter_upwards [h] with k hk
  have hp : 0 < (2:ℝ)^k := by positivity
  have hl : chordLoss k ≤ (2:ℝ)^k := by
    unfold chordLoss
    exact Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
  have hn := Block.curlCost_nonneg hc
  refine (mul_le_mul_of_nonneg_left hl (by positivity :
    0 ≤ Block.curlCost c * ((2:ℝ)^k)^(-2:ℝ) * D)).trans ?_
  rw [Real.rpow_neg hp.le,Real.rpow_two]
  field_simp
  rw [div_le_iff₀ (by positivity),one_mul,sq]
  exact mul_le_mul_of_nonneg_right hk hp.le

variable [NeZero N] [NeZero T]

theorem gaussLift_constraint (hc : 0 < c) (hM : 0 < M) (k : ℕ) (A : Target N T → ℝ) :
    constraintMatrix N T k *ᵥ gaussLift M k c A = A := by
  apply channel_ext
  intro i
  rw [constraintMatrix,matrix_channel,gaussLift,channel_ch]
  exact down_gaussUp hc hM k _

theorem gaussLift_curvature (hc : 0 < c) (hM : 0 < M) (k : ℕ) (A : Target N T → ℝ)
    (hk : 0 ≤ K) (hb : ∀ f, |baseCurl A f| ≤ K) (f : Faces N T k) :
    |(curlMatrix N T k *ᵥ gaussLift M k c A) f| ≤
      Block.curlCost c * ((2:ℝ)^k)^(-2:ℝ) * K := by
  rw [curlMatrix,matrix_action]
  exact gaussUp_curvature hc hM k (channel A f.2) hk (fun g => hb (g,f.2)) f.1

theorem gaussLift_margin (hc : 0 < c) (hd : 0 < D) :
    ∀ᶠ k : ℕ in atTop, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ M : ℕ, 0 < M →
      ∀ (A : Target N T → ℝ) (K : ℝ), 0 ≤ K → (∀ f, |baseCurl A f| ≤ K) →
      ∀ f, |(curlMatrix N T k *ᵥ gaussLift M k c A) f| ≤ K/(D*chordLoss k) := by
  filter_upwards [linear_grouping hc hd] with k h
  intro N T _ _ M hM A K hk hb f
  apply (gaussLift_curvature hc hM k A hk hb f).trans
  apply (le_div_iff₀ (mul_pos hd (chordLoss_pos k))).mpr
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h hk).trans_eq (one_mul K))
  ring

end KS.Flat
