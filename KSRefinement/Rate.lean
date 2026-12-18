import KSRefinement.Scales
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring

/-!
# Balancing the short-distance and stability estimates

Definitions use x = log (L/a), y = log (L/b), z = log (L/S).
The constants A and c multiply the positive and negative terms, respectively.
B is the stability constant after substituting M ≤ A exp(10z).
-/

noncomputable section
open Filter Real Topology
namespace KS

def kappa : ℝ := 1 / 100000000000
theorem kappa_pos : 0 < kappa := by norm_num [kappa]
theorem kappa_lt_one : kappa < 1 := by norm_num [kappa]

def modulus (c x : ℝ) := exp (-c * x ^ kappa)

def logCost (A C x y : ℝ) :=
  A * (exp (-2*y) + C * exp (4*y - (x-y)/8))

def rare (c z : ℝ) := exp (-c * exp (z/200))

def growth (B y z : ℝ) := exp (B * exp (10000000*z) - 17*y/1000)

/-- Explicit comparison costs with two possibly different constants:
A bounds the physical data and C the Taylor coefficients. -/
def lawCost (A C c x y : ℝ) := 4 * logCost A C x y + 2 * rare c y
def obsCost (A B c y z : ℝ) :=
  (A+3) * growth B y z + 2 * (rare c z + A * (A * rare c z))

def totalConst (A C : ℝ) := 2*(4*A*(1+C)+2) + 2*(A+3+2*(1+A*A))

theorem scaled_power_le {p q A B : ℝ} (hpq : p < q) (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop, A * x ^ p ≤ B * x ^ q := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually
      (eventually_ge_atTop (A / B))] with x hx h
  have h' : A ≤ x ^ (q - p) * B := (div_le_iff₀ hB).mp h
  rw [rpow_sub hx] at h'
  have h'' := mul_le_mul_of_nonneg_right h' (rpow_pos_of_pos hx p).le
  rwa [mul_right_comm (x ^ q / x ^ p), div_mul_cancel₀ _ (rpow_pos_of_pos hx p).ne',
    mul_comm (x ^ q)] at h''

theorem scaled_power_linear {p A B : ℝ} (hp : p < 1) (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop, A * x ^ p ≤ B * x := by
  simpa only [rpow_one] using scaled_power_le (A := A) hp hB

theorem modulus_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (modulus c) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp
    ((tendsto_rpow_atTop kappa_pos).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

/-- The two exponential laws for large-field and Gaussian failures. -/
theorem rare_mono {c y z : ℝ} (hc : 0 < c) (hyz : z ≤ y) :
    rare c y ≤ rare c z := by
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (exp_le_exp.mpr (by linarith))
    (neg_nonpos.mpr hc.le))

theorem rare_le {x z c : ℝ} (hx : 1 ≤ x) (hc : 0 < c)
    (hz : log x / 100000000 ≤ z) : rare c z ≤ modulus c x := by
  have hx' : 0 < x := by linarith
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
  rw [rpow_def_of_pos hx']
  apply exp_le_exp.mpr
  unfold kappa
  linarith [log_nonneg hx]

/-- Exponential amplification is sublinear in the *log* of inverse mesh. -/
theorem growth_le {B c x y z : ℝ} (hB : 0 < B) (hx : 1 ≤ x)
    (hy : x / 64 ≤ y) (hz : z ≤ 2 * log x / 100000000)
    (ha : B * x ^ (1/5 : ℝ) ≤ (1/10000 : ℝ) * x)
    (hb : c * x ^ kappa ≤ (1/10000 : ℝ) * x) : growth B y z ≤ modulus c x := by
  have ht : exp (10000000*z) ≤ x ^ (1/5 : ℝ) := by
    rw [rpow_def_of_pos (by linarith : 0 < x)]
    exact exp_le_exp.mpr (by linarith)
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left ht hB.le]

theorem logCost_nonneg {A C x y : ℝ} (hA : 1 ≤ A) (hC : 0 < C) :
    0 ≤ logCost A C x y := by
  unfold logCost
  have : 0 < A := by linarith
  positivity

theorem law_decay {A C x y c : ℝ} (hA : 1 ≤ A) (hC : 0 < C)
    (hy : x / 64 ≤ y) (hy' : y ≤ x / 48)
    (hb : c * x ^ kappa ≤ (1/10000 : ℝ) * x) (hrare : rare c y ≤ modulus c x) :
    lawCost A C c x y ≤ (4*A*(1+C)+2) * modulus c x := by
  have h1 : exp (-2*y) ≤ modulus c x := exp_le_exp.mpr (by linarith)
  have h2 : exp (4*y - (x-y)/8) ≤ modulus c x := exp_le_exp.mpr (by linarith)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hC.le))
    (show 0 ≤ A by linarith)
  unfold lawCost logCost
  linarith

theorem balance {A B C c K T : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (hC : 0 < C)
    (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ y z, Scales x y z K T →
      2 * lawCost A C c x y + obsCost A B c y z + obsCost A B c y z ≤
        totalConst A C * modulus c x := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    scaled_power_linear (A := B) (show (1/5:ℝ) < 1 by norm_num)
      (show (0:ℝ) < 1/10000 by norm_num),
    scaled_power_linear (A := c) kappa_lt_one (show (0:ℝ) < 1/10000 by norm_num)]
    with x hx ha hb y z hs
  have hz := rare_le hx hc hs.lower
  have hL := law_decay hA hC hs.coarse hs.fine hb ((rare_mono hc hs.order).trans hz)
  have hg := growth_le hB hx hs.coarse hs.upper ha hb
  have h₀ : 0 ≤ A := by linarith
  have ho : obsCost A B c y z ≤ (A+3+2*(1+A*A))*modulus c x := by
    unfold obsCost
    linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ A + 3 by linarith),
      mul_le_mul_of_nonneg_left hz (mul_nonneg h₀ h₀)]
  unfold totalConst
  linarith

/-- The target modulus decays to zero but dominates every fixed power of a/L. -/
theorem slower_than_power {p c : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => modulus c x / exp (-p*x)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < p/2 by linarith)))
  filter_upwards [scaled_power_linear (A := c) kappa_lt_one
    (show 0 < p/2 by linarith)] with x hx
  change exp (p/2 * x) ≤ exp (-c * x ^ kappa) / exp (-p*x)
  rw [← exp_sub]
  exact exp_le_exp.mpr (by linarith)

theorem summable_modulus (N : ℕ) (hN : 0 < N) {c : ℝ} (hc : 0 < c) :
    Summable (fun n => modulus c (level N n)) := by
  apply Summable.of_norm_bounded_eventually (g := fun n : ℕ => (n:ℝ) ^ (-2:ℝ))
    (Real.summable_nat_rpow.mpr (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h₀ : 0 < c * log 2 ^ kappa / 2 := by positivity
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop kappa_pos).bound h₀)]
    with n hn h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hn'),
    abs_of_nonneg (rpow_pos_of_pos hn₀ kappa).le] at h
  have hpow := rpow_le_rpow (mul_nonneg hn₀.le hl.le)
    (show (n:ℝ) * log 2 ≤ level N n from le_add_of_nonneg_left (log_nonneg hN')) kappa_pos.le
  rw [Real.mul_rpow hn₀.le hl.le] at hpow
  rw [modulus, Real.norm_eq_abs, abs_of_pos (exp_pos _), rpow_def_of_pos hn₀ (-2)]
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hpow hc.le])

end KS
