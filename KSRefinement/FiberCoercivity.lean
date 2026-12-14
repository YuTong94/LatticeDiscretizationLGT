import KSRefinement.FiberBounds

/-!
# The uniform ellipticity estimate (G1) for the actual tent symbols

The normalized gradient and Laplacian inverse in Gaussian.Symbols are
d/|θ| and |θ|²/Δ. They are only used away from zero. At zero the proof
uses the unaliased component of the divergence identity.
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent

variable {N : ℕ} (hN : 0 < N) {θ : Momentum} (hθ : ∀ i, |θ i| ≤ π)

def symbols (hN : 0 < N) (θ : Momentum) :
    Gaussian.Symbols (Alias N) (Links N) (Scalar N) ℂ Vector (Faces N) where
  curl := (curl N θ).restrictScalars ℝ
  div := (divergence N θ).restrictScalars ℝ
  gradNorm := gradNorm θ
  low := (low hN).restrictScalars ℝ
  eval := (eval hN).restrictScalars ℝ
  L := (L N θ).restrictScalars ℝ
  M := (M N θ).restrictScalars ℝ
  Mstar := (Mstar N θ).restrictScalars ℝ
  J := (J N θ).restrictScalars ℝ
  d := (frequency θ)⁻¹ • (grad N θ).restrictScalars ℝ
  D := (frequency θ)⁻¹ • (coarse θ).restrictScalars ℝ
  m a := vertex N (shifted θ a)
  j := ratio θ
  origin := origin hN

theorem scalar_identity (θ : Momentum) (z : ℂ) :
    M N θ (J N θ (Mstar N θ z)) =
      (∑ m : Alias N, vertex N (shifted θ m)^2 * ratio θ m) • z := by
  rw [M_apply,Complex.real_smul,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro m _
  rw [J_apply,Mstar_apply,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

include hN hθ

theorem lap_pos (ht : 0 < frequency θ) (m : Alias N) : 0 < lambda θ m :=
  lt_of_lt_of_le (mul_pos (by positivity) (frequency_pos ht)) (lap_lower hN hθ m)

theorem inverse_identity (ht : 0 < frequency θ) (v : Scalar N) :
    divergence N θ (grad N θ (J N θ v)) = (frequency θ)^2 • v := by
  apply PiLp.ext
  intro m
  rw [lap_apply,J_apply,PiLp.smul_apply,Complex.real_smul,frequency_sq,
    ← mul_assoc,← Complex.ofReal_mul,ratio,mul_div_cancel₀ _ (lap_pos hN hθ ht m).ne']

theorem base_ratio (ht : 0 < frequency θ) : 1 ≤ ratio θ (origin hN) := by
  rw [ratio,one_le_div (lap_pos hN hθ ht _),lambda,alias_origin]
  exact lap_upper hN θ

theorem estimates : Gaussian.Estimates (symbols hN θ) (frequency θ) 128 := by
  refine {
    one_le := by norm_num
    freq := sqrt_nonneg _
    freq_le := frequency_bound hθ
    hodge := hodge θ
    grad_nonneg := fun _ => sqrt_nonneg _
    high := fun x => (high_bound hN hθ x).trans (le_mul_of_one_le_left
      (show 0 ≤ gradNorm θ x from sqrt_nonneg _) (by norm_num))
    low_bound := low_bound hN hθ
    contractL := contractL hN hθ
    contractM := contractM hN hθ
    contractStar := contractStar hN hθ
    contractEval := eval_bound hN
    zero_div := zero_div hN θ
    zero_star := zero_star hN θ
    gap := fun _ x => (fine_gap hN hθ x).trans (mul_le_mul_of_nonneg_right
      (by norm_num) (show 0 ≤ gradNorm θ x from sqrt_nonneg _))
    gap_coarse := ?_
    inverse_bound := fun ht v => (J_bound hN hθ ht v).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
    inverse_eq := ?_
    exact_curl := ?_
    commute := ?_
    scalar_row := fun _ => scalar_identity θ
    positive := fun ht i => (ratio_bounds hN hθ ht i).1.le
    base_m := ?_
    base_j := fun ht => (base_ratio hN hθ ht).trans
      (le_mul_of_one_le_left (ratio_bounds hN hθ ht _).1.le (by norm_num)) }
  · intro ht z
    change ‖z‖ ≤ 128 * ‖(frequency θ)⁻¹ • coarse θ z‖
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,mul_left_comm,
      le_inv_mul_iff₀ ht]
    exact (coarse_gap hθ z).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  · intro ht v
    change divergence N θ ((frequency θ)⁻¹ • grad N θ (J N θ v)) = _
    rw [ContinuousLinearMap.map_smul_of_tower,inverse_identity hN hθ ht,smul_smul,sq,inv_mul_cancel_left₀ ht.ne']
  · intro _ v
    change curl N θ ((frequency θ)⁻¹ • grad N θ v) = 0
    rw [ContinuousLinearMap.map_smul_of_tower,exact,smul_zero]
  · intro _ v
    change L N θ ((frequency θ)⁻¹ • grad N θ v) = (frequency θ)⁻¹ • coarse θ (M N θ v)
    rw [ContinuousLinearMap.map_smul_of_tower,commute hN]
  intro _
  change 1 ≤ 128 * vertex N (shifted θ (origin hN))
  rw [alias_origin]
  linarith only [(pow_le_pow_left₀ (by norm_num) half_chord 6).trans (vertex_lower hN hθ)]

def ellipticity := 3 * Gaussian.coefficient 128 ^ 2

theorem estimate {x : Links N} {f : ℂ} {g : Scalar N}
    (hs : divergence N θ x = Mstar N θ f + g) :
    ‖x‖^2 + energy θ x ≤ ellipticity * (‖curl N θ x‖^2 + ‖g‖^2 + ‖L N θ x‖^2) := by
  rw [← gradNorm_sq]
  exact (estimates hN hθ).G1_fiber (x := x) (f := f) (g := g) hs

end KS.Fiber
