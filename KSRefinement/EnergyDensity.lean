import KSRefinement.EnergyChannels

/-!
# Integrated quadratic energy assigned to one microscopic site

The coefficients are bilinear with the factor 1/2 already included.
Both inputs are coarse unit sources on the infinite lattice.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge size)
open Fiber (Dir)
open KS.Dyadic (quarter quarter_pos)
open Finset Real

variable {c : ℝ} {N : ℕ} {y : Site}

def factor (c : ℝ) (i : Dir) := if i = 0 then c / 2 else 1 / (2*c)

def density (N : ℕ) (c : ℝ) (x : Site) (a b : Edge) :=
  ∑ i, factor c i * mean (channel N c a x i * channel N c b x i)

def densityCost (c : ℝ) := 3 * (c + 1/c) * curveCost c ^ 2
def densityChange (c : ℝ) := 6 * (c + 1/c) * curveCost c * changeCost c

theorem densityCost_pos (hc : 0 < c) : 0 < densityCost c := by
  have := curveCost_pos hc
  unfold densityCost
  positivity

theorem densityChange_pos (hc : 0 < c) : 0 < densityChange c := by
  have := curveCost_pos hc
  have := changeCost_pos hc
  unfold densityChange
  positivity

theorem factor_pos (hc : 0 < c) (i : Dir) : 0 < factor c i := by
  unfold factor
  split <;> positivity

theorem factor_le (hc : 0 < c) (i : Dir) : factor c i ≤ c + 1/c := by
  unfold factor
  split
  · exact (half_le_self hc.le).trans (le_add_of_nonneg_right (by positivity))
  exact (one_div_le_one_div_of_le hc (by linarith only [hc])).trans
    (le_add_of_nonneg_left hc.le)

theorem mean_square (f : Curve) : 0 ≤ mean (f*f) := by
  rw [mean,J_apply]
  exact intervalIntegral.integral_nonneg (by simp) (fun _ _ => mul_self_nonneg _)

theorem density_nonneg (hc : 0 < c) (N : ℕ) (x : Site) (a : Edge) : 0 ≤ density N c x a a :=
  sum_nonneg fun i _ => mul_nonneg (factor_pos hc i).le (mean_square _)

theorem density_comm (N : ℕ) (c : ℝ) (x : Site) (a b : Edge) :
    density N c x a b = density N c x b a :=
  sum_congr rfl fun _ _ => by rw [mul_comm (channel _ _ _ _ _)]

theorem density_bound (hc : Short c) (hN : 0 < N) (x : Site) (a b : Edge) :
    |density N c x a b| ≤ densityCost c * weight N c a x * weight N c b x := by
  have hp := hc.1
  have hu := curveCost_pos hp
  let W := (c+1/c) * ((curveCost c * weight N c a x) * (curveCost c * weight N c b x))
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (g := fun _ => W) (fun i _ => ?_)).trans_eq ?_)
  · rw [abs_mul,abs_of_pos (factor_pos hp i)]
    have := weight_pos N c a x
    exact mul_le_mul (factor_le hp i) ((mean_le _).trans ((norm_mul_le _ _).trans
      (mul_le_mul (channel_bound hc hN a x i) (channel_bound hc hN b x i)
        (norm_nonneg _) (by positivity)))) (abs_nonneg _) (by positivity)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,densityCost]
  unfold W
  push_cast
  ring

theorem mean_pair_error {X Y U V : Curve} {D A t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ A)
    (hx : ‖X‖ ≤ A) (hv : ‖V‖ ≤ A) (hxu : t * ‖X - U‖ ≤ D)
    (hyv : t * ‖Y - V‖ ≤ D) :
    t * |mean (X * Y) - mean (U * V)| ≤ 2 * A * D := by
  rw [← mean_sub,show X*Y-U*V = X*(Y-V)+(X-U)*V by ring]
  refine (mul_le_mul_of_nonneg_left ((mean_le _).trans ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))) ht).trans ?_
  rw [mul_add,mul_left_comm t,← mul_assoc t]
  have hd := (mul_nonneg ht (norm_nonneg _)).trans hxu
  exact (add_le_add (mul_le_mul hx hyv (by positivity) ha)
    (mul_le_mul hxu hv (norm_nonneg _) hd)).trans_eq (by ring)

theorem density_error (hc : Short c) (hN : 0 < N) (x : Site) (hy : size y ≤ 3)
    (a b : Edge) :
    |density N c x a b - density (2*N) c ((2:ℕ) • x + y) a b| ≤
      densityChange c / quarter N := by
  have hp := hc.1
  have ht := quarter_pos hN
  have h2 := Nat.mul_pos (by decide : 0 < 2) hN
  let W := (c+1/c) * (2 * curveCost c * changeCost c)
  rw [density,density,← sum_sub_distrib,le_div_iff₀ ht,mul_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => W) (fun i _ => ?_)).trans_eq ?_
  · rw [← mul_sub,abs_mul,abs_of_pos (factor_pos hp i),mul_left_comm]
    exact mul_le_mul (factor_le hp i) (mean_pair_error ht.le (curveCost_pos hp).le
      (channel_le hc hN a x i) (channel_le hc h2 b _ i) (channel_change hc hN a x hy i)
      (channel_change hc hN b x hy i)) (by positivity) (by positivity)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,densityChange]
  unfold W
  push_cast
  ring

end KS.SlabTime
