import KSRefinement.EnergyData
import KSRefinement.BlockComparison

/-!
# Comparing the three integrands of the quadratic density

The two velocities and the magnetic flux are measured on the same
rescaled time interval. The magnetic channel is indexed by zero.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge size)
open Fiber (Dir)
open KS.Dyadic (quarter quarter_pos quarter_sq)
open Real

variable {c : ℝ} {N : ℕ} {y : Site}

def channel (N : ℕ) (c : ℝ) (b : Edge) (x : Site) : Dir → Curve :=
  ![spatial N c b x,(electric N c b x).1,(electric N c b x).2]

def first : Dir → Dir := ![1,0,0]
def second : Dir → Dir := ![2,1,2]

theorem channel_bound (hc : Short c) (hN : 0 < N) (b : Edge) (x : Site) (i : Dir) :
    ‖channel N c b x i‖ ≤ curveCost c * weight N c b x := by
  fin_cases i
  · exact spatial_bound hc hN b x
  · exact (norm_fst_le _).trans (electric_bound hc hN b x)
  · exact (norm_snd_le _).trans (electric_bound hc hN b x)

theorem channel_le (hc : Short c) (hN : 0 < N) (b : Edge) (x : Site) (i : Dir) :
    ‖channel N c b x i‖ ≤ curveCost c :=
  (channel_bound hc hN b x i).trans
    (mul_le_of_le_one_right (curveCost_pos hc.1).le (weight_le hc.1 _ _ _))

theorem channel_error (hc : Short c) (hN : 0 < N) (b : Edge) (x : Site) (i : Dir) :
    ‖channel N c b x i - constant (face N c b x (first i) (second i))‖ ≤
      17 * (localCost c / √(N:ℝ)) := by
  have hl := localCost_pos hc.1
  have he := ((local_data hc.1 hN b).electric_error hc x).trans
    (mul_le_of_le_one_right (by positivity) (weight_le hc.1 _ _ _))
  have he' := he.trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 17)
    (by positivity))
  fin_cases i
  · exact ((local_data hc.1 hN b).magnetic_error hc x).trans
      (mul_le_of_le_one_right (by positivity) (weight_le hc.1 _ _ _))
  · exact (norm_fst_le _).trans he'
  · exact (norm_snd_le _).trans he'

theorem channel_quarter (hc : Short c) {M : ℕ} (hN : 0 < N) (hm : N ≤ M)
    (b : Edge) (x : Site) (i : Dir) :
    quarter N * ‖channel M c b x i - constant (face M c b x (first i) (second i))‖ ≤
      17 * localCost c := by
  have hp := quarter_pos hN
  have hl := localCost_pos hc.1
  have hx : quarter N ≤ √(M:ℝ) := by
    refine le_trans ?_ (sqrt_le_sqrt (Nat.cast_le.mpr hm))
    rw [← quarter_sq,sq]
    exact le_mul_of_one_le_right hp.le (Dyadic.quarter_one hN)
  refine (mul_le_mul hx (channel_error hc (hN.trans_le hm) b x i) (norm_nonneg _)
    (sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm,mul_div_cancel₀ _ (hp.trans_le hx).ne']

theorem face_quarter (hc : 0 < c) (hN : 2 ≤ N) (b : Edge) (x : Site) (hy : size y ≤ 3)
    (i j : Dir) :
    quarter N * ‖constant (face N c b x i j) -
      constant (face (2*N) c b ((2:ℕ) • x+y) i j)‖ ≤ 2 * Dyadic.stepCost c := by
  rw [constant_sub,constant_norm,face,face,sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (quarter_pos (by omega)).le).trans ?_
  rw [mul_add,two_mul (Dyadic.stepCost c)]
  exact add_le_add (Dyadic.nearby hc hN x hy j i b) (Dyadic.nearby hc hN x hy i j b)

def changeCost (c : ℝ) := 2 * curveCost c + 34 * localCost c + 2 * Dyadic.stepCost c

theorem changeCost_pos (hc : 0 < c) : 0 < changeCost c := by
  have := curveCost_pos hc
  have := localCost_pos hc
  have := Dyadic.stepCost_pos hc
  unfold changeCost
  positivity

theorem channel_change (hc : Short c) (hN : 0 < N) (b : Edge) (x : Site)
    (hy : size y ≤ 3) (i : Dir) :
    quarter N * ‖channel N c b x i - channel (2*N) c b ((2:ℕ) • x+y) i‖ ≤ changeCost c := by
  have h2 := Nat.mul_pos (by decide : 0 < 2) hN
  have hp := curveCost_pos hc.1
  rw [changeCost]
  by_cases hh : N = 1
  · rw [show quarter N = 1 by simp [hh,quarter],one_mul]
    refine ((norm_sub_le _ _).trans (add_le_add (channel_le hc hN b x i)
      (channel_le hc h2 b _ i))).trans ?_
    linarith only [localCost_pos hc.1,Dyadic.stepCost_pos hc.1]
  let F := constant (face N c b x (first i) (second i))
  let G := constant (face (2*N) c b ((2:ℕ) • x+y) (first i) (second i))
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ F _).trans
    (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub F G _))) (quarter_pos hN).le).trans ?_
  rw [mul_add,mul_add,norm_sub_rev G]
  refine (add_le_add (channel_quarter hc hN le_rfl _ _ _) (add_le_add
    (face_quarter hc.1 (by omega : 2 ≤ N) b x hy _ _)
    (channel_quarter hc hN (by omega : N ≤ 2*N) _ _ _))).trans ?_
  linarith only [hp]

end KS.SlabTime
