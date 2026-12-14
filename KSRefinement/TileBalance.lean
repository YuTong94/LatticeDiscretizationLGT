import KSRefinement.TileLayout

/-!
# Uniform scalar estimates for the regular part of (R2)

If two recorded levels are separated by at most D dyadic steps, both
the deterministic loss and the entropy cost per current tile have
constants depending only on D and the original moment estimate.
-/

noncomputable section
namespace KS.Tile
open Real Chessboard Grid

structure Budget where
  D : ℕ
  rate : ℝ
  entropy : ℝ
  cutoff : ℝ
  hr : 0 < rate
  he : 0 < entropy
  hc : 0 < cutoff

namespace Budget
variable (B : Budget)

def K := loss^B.D

theorem positive : 0 < B.K :=
  pow_pos (lt_of_lt_of_le zero_lt_one loss_ge) _

def a := B.entropy * 8^3 * ((2:ℝ)^B.D)^3 * (B.D+1)

theorem a_pos : 0 < B.a := by
  have := B.he
  unfold a
  positivity

def gain := B.rate * B.cutoff / (8*B.K)

theorem gain_pos : 0 < B.gain := by
  have := B.hr
  have := B.hc
  have := B.positive
  unfold gain
  positivity

def Payment (x : ℝ) (R : ℕ) := B.entropy * (8^3 * R) * log (2+x)

theorem log_ratio {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 2^B.D * x) (hp : 0 ≤ y) :
    log (2+y) ≤ (B.D+1)*log (2+x) := by
  have hl := Real.log_le_log (by positivity : 0 < 2+y) (show 2+y ≤ 2^B.D*(2+x) by
    linarith only [hy,one_le_pow₀ (n := B.D) (by norm_num : (1:ℝ) ≤ 2)])
  rw [log_mul (by positivity) (by positivity),log_pow] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 2)
    (le_add_of_nonneg_right hx)) (Nat.cast_nonneg (α := ℝ) B.D)]

theorem pay_le {x y : ℝ} {R S : ℕ} (hx : 0 ≤ x) (hy : y ≤ 2^B.D * x) (hp : 0 ≤ y)
    (hs : (S:ℝ) ≤ ((2:ℝ)^B.D)^3 * R) :
    B.Payment y S ≤ B.a * log (2+x) * R := by
  have hl := log_nonneg (by linarith : 1 ≤ 2+y)
  have he := B.he
  unfold Payment a
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num :
    0 ≤ (8:ℝ)^3)) he.le) (B.log_ratio hx hy hp) hl (by positivity)).trans_eq ?_
  ring

theorem gain_le {x y d q : ℝ} (hx : 0 < x) (hy : x ≤ y) (hd : B.cutoff * scale x / x ≤ d)
    (hq : q ≤ B.gain) (R : ℕ) :
    8*q*scale x * R ≤ B.rate*y * (d*R/B.K) := by
  have hR := B.hr
  have hC := B.hc
  have hK := B.positive
  have hs : 0 ≤ scale x := Real.rpow_nonneg hx.le _
  have h : B.cutoff * scale x ≤ d*y := ((div_le_iff₀ hx).mp hd).trans
    (mul_le_mul_of_nonneg_left hy ((by positivity : 0 ≤ B.cutoff * scale x / x).trans hd))
  calc
    _ ≤ 8*B.gain*scale x * R := by gcongr
    _ = B.rate*(B.cutoff*scale x)*R/B.K := by unfold gain; field_simp; ring
    _ ≤ B.rate*(d*y)*R/B.K := by gcongr
    _ = _ := by ring

end Budget
namespace Layout
variable {N T : ℕ} (L : Layout N T)

def side := ((N*2^L.i:ℕ):ℝ)

theorem side_pos [NeZero N] : 0 < L.side := Nat.cast_pos.mpr (NeZero.pos _)

theorem ratio {M : Layout N T} (h : L.i ≤ M.i) (X : ℕ) :
    X*2^M.i = X*2^L.i*2^(M.i-L.i) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le h]

theorem side_mul {M : Layout N T} (h : L.i ≤ M.i) :
    M.side = (2:ℝ)^(M.i-L.i)*L.side := by
  rw [side,L.ratio h,side,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

theorem side_mono {M : Layout N T} (h : L.i ≤ M.i) : L.side ≤ M.side := by
  rw [L.side_mul h]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))

theorem side_le {M : Layout N T} {D : ℕ} (h : L.i ≤ M.i) (hd : M.i-L.i ≤ D) :
    M.side ≤ 2^D * L.side := by
  rw [L.side_mul h]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (Nat.cast_nonneg _)

theorem m_ratio {M : Layout N T} (h : L.i ≤ M.i) : 8*M.m = (2^(M.i-L.i))^3 * (8*L.m) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8^3)
  rw [← M.vertices,mul_left_comm (8^3:ℕ),← L.vertices,L.ratio h N,L.ratio h T]
  ring

theorem pay_le [NeZero N] (B : Budget) {M : Layout N T} (h : L.i ≤ M.i) (hd : M.i-L.i ≤ B.D) :
    B.Payment M.side (8*M.m) ≤ B.a * log (2+L.side) * ((8*L.m:ℕ):ℝ) := by
  apply B.pay_le L.side_pos.le (L.side_le h hd) M.side_pos.le
  rw [L.m_ratio h,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hd) 3) (Nat.cast_nonneg _)

end Layout
end KS.Tile
