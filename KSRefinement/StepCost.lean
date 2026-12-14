import KSRefinement.InitialAction
import KSRefinement.ShellIntegral

/-!
# Converting the two extensive errors to the incoming mesh

One remainder is evaluated on the fine grid and one on the coarse
grid. For a fixed maximum stride the same bound covers all shorter
preliminary groups.
-/
noncomputable section
namespace KS.Tile
open Real Filter Trial Trial.Segment

def localCoupling (N : ℕ) (ρ : ℝ) (i : ℕ) := ρ / exp (level N i)

variable {N T i j k : ℕ} {ρ A B V D : ℝ}

theorem localCoupling_pos (hr : 0 < ρ) (N i : ℕ) : 0 < localCoupling N ρ i :=
  div_pos hr (exp_pos _)

theorem small_coupling (N : ℕ) (ρ : ℝ) {τ : ℝ} (ht : 0 < τ) :
    ∃ n : ℕ, ∀ i ≥ n, localCoupling N ρ i ≤ τ := by
  apply eventually_atTop.mp
  filter_upwards [((tendsto_exp_atTop.comp (level_top N)).eventually
    (eventually_ge_atTop (ρ/τ)))] with i hi
  rw [localCoupling,div_le_iff₀ (exp_pos _),mul_comm]
  exact (div_le_iff₀ ht).mp hi

theorem residual_mono (N i : ℕ) (h : A ≤ B) : residual N i A ≤ residual N i B :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h zero_le_two) (exp_pos _).le

theorem residual_stride (N : ℕ) [NeZero N] (hi : i ≤ j+k) (ha : 0 ≤ A) :
    residual N j A ≤ residual N i ((2:ℝ)^(2*k) * A) := by
  have h₁ : exp (level N i) ≤ exp (level N j) * 2^k := by
    rw [mesh,mesh]
    push_cast
    rw [mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (Nat.cast_nonneg _)
  have hv (n : ℕ) (b : ℝ) : residual N n b = (b/2)/exp (level N n)^2 := by
    simpa only [show 2*(b/2) = b by ring] using residual_eq N n (b/2)
  rw [hv,hv,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h₁ 2)
    (by positivity : 0 ≤ A/2)).trans_eq ?_
  rw [mul_comm 2 k,pow_mul (2:ℝ)]
  ring

def groupedCost (N T k : ℕ) (ρ A V D B : ℝ) :=
  fee N T ρ (A*V) + 2^(2*k) * fee N T ρ (6 * loopCost D B)

theorem grouped_nonneg (N T k : ℕ) (hr : 0 < ρ) (ha : 0 < A) (hv : 0 ≤ V)
    (hd : 0 ≤ D) (hb : 0 ≤ B) : 0 ≤ groupedCost N T k ρ A V D B :=
  add_nonneg (fee_nonneg _ _ hr (mul_nonneg ha.le hv)) (mul_nonneg (by positivity)
    (fee_nonneg _ _ hr (mul_nonneg (by norm_num) (loopCost_nonneg hd hb))))

theorem grouped_residual (N T : ℕ) [NeZero N] (hr : 0 < ρ) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hi : i ≤ j+k) (A V : ℝ) :
    A * (V * volume (N*2^i) (T*2^i)) * (localCoupling N ρ i)^5 +
      volume (N*2^j) (T*2^j) * (6 * loopCost D B * (localCoupling N ρ j)^5) ≤
      residual N i (groupedCost N T k ρ A V D B) := by
  rw [groupedCost,residual_add,localCoupling,localCoupling,volume_fee N T j,← volume_fee N T i]
  refine add_le_add (le_of_eq ?_) (residual_stride N hi
    (fee_nonneg _ _ hr (mul_nonneg (by norm_num) (loopCost_nonneg hd hb))))
  ring

end KS.Tile
