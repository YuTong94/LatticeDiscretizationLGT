import KSRefinement.SpatialNoise

/-!
# Spatial column estimate for a quadratic interaction

One argument carries a normalized spatial sum, the other only a
supremum bound. This asymmetric estimate permits independent sums
over both contributing shell indices.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {μ r a b C D : ℝ}
variable {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
  {Q : Tile.ShellChart A k} {d : Decay.KernelCost} {v : Target N T → ℝ}

omit [NeZero T] in
theorem weighted_input {p : ChartData N T k} {f : Vertex N → ℝ}
    (hf : Envelope f C) (h : ∀ i, |readInput p i| ≤ f (foot (inputPos N T k i)))
    (z : Center N T) (i l : InputAxis N T k) (hμ : 0 ≤ μ) :
    |readInput p i| ≤ average μ f (foot z) * pairWeight μ z i l := by
  apply ((h i).trans (hf.point hμ z _)).trans
  apply mul_le_mul_of_nonneg_left _ (average_nonneg hf _ _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left ..) hμ)

theorem Spread.response {p q : ChartData N T k}
    (hp : Spread (inputPos N T k) (readInput p) C)
    (hq : ‖q‖ ≤ D) (hQ : Q.AdjustedRows d) (m : ℕ) :
    Spread (coarsePos (N*2^k) (T*2^k))
      (Q.adjustedSecond N T m p q) (chartCost d * (C*D)) := by
  obtain ⟨f,hf,he⟩ := hp
  have hd := (norm_nonneg _).trans hq
  rw [chartCost,show d.size * kernelCost d.rate * (C*D) =
    d.size * D * (kernelCost d.rate * C) by ring]
  refine spread_output hf d.pos rfl (by positivity) (mul_nonneg d.nonneg hd) ?_
  intro e
  let z := outPos N T k e.1
  let v := average d.rate f (foot z)
  have hz : foot z = parent N (2^k) e.1.1.2 := foot_parent N T _ _
  have hv : 0 ≤ v := average_nonneg hf _ _
  rw [Q.adjustedSecond_sum,← hz,show d.size*D*v = (v*D)*d.size by ring]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hQ N T m e).2 (mul_nonneg hv hd))
  rw [mul_sum]
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs ..).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_mul]
  apply (mul_le_mul (weighted_input hf he z i j d.pos.le)
    (mul_le_mul_of_nonneg_right ((input_abs q j).trans hq) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg hv (exp_pos _).le)).trans_eq
  change v * pairWeight d.rate z i j * (D * _) = v*D * (pairWeight d.rate z i j * _)
  ring

end KS.Reconstruction.Spatial
