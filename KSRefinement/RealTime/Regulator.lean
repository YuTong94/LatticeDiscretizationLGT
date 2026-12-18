import KSRefinement.RealTime.Endpoints
import KSRefinement.Rate

/-!
# Choosing the regulator and tracking one logarithm

The previous comparison is C exp(-c x^κ). Choose u near x^(-κ/4).
The two rectangle estimates then give a suppression exponent of
order x^(κ/2), leaving room for the slower boundary estimate.
-/
noncomputable section
namespace KS.RealTime
open Real Filter Topology

def logs (q : ℕ) (x : ℝ) := log^[q] x

theorem logs_succ (q : ℕ) (x : ℝ) : logs (q+1) x = log (logs q x) :=
  Function.iterate_succ_apply' _ _ _

theorem logs_top (q : ℕ) : Tendsto (logs q) atTop atTop := by
  induction q with
  | zero => exact tendsto_id
  | succ q ih => exact (tendsto_log_atTop.comp ih).congr (fun x => (logs_succ q x).symm)

theorem logs_le (q : ℕ) : ∀ᶠ x in atTop, logs q x ≤ x := by
  induction q with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ q ih =>
    filter_upwards [ih,(logs_top q).eventually (eventually_gt_atTop 0)] with x h hp
    rw [logs_succ]
    linarith [log_le_sub_one_of_pos hp]

def shrink (d : ℝ) := d * (kappa/8)^kappa

theorem shrink_pos {d : ℝ} (hd : 0 < d) : 0 < shrink d := by
  have := kappa_pos
  unfold shrink
  positivity

private theorem grid_fine {p c : ℝ} (hp : 0 < p) (_hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 16 * exp (-p*x) ≤ x ^ (-(kappa/4)) * exp (-(c/4*x^kappa)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*log 16 / p),
    log_eventually_le (show 0 < p/kappa from div_pos hp kappa_pos),
    scaled_power_linear (A := c/4) kappa_lt_one (show 0 < p/4 by positivity)] with x hx hl hg hs
  rw [← exp_log (by norm_num : (0:ℝ) < 16),← exp_add,rpow_def_of_pos hx,← exp_add,exp_le_exp]
  rw [div_mul_eq_mul_div] at hg
  linarith only [(div_le_iff₀ hp).mp hl,(le_div_iff₀ kappa_pos).mp hg,hs,mul_pos hp hx]

private theorem start_bound {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, C * modulus c x ≤ 8 * exp (-(2*(c/4*x^kappa))) := by
  filter_upwards [(tendsto_rpow_atTop kappa_pos).eventually
    (eventually_ge_atTop (2*log C/c))] with x hx
  unfold modulus
  conv_lhs => lhs; rw [← exp_log hC]
  rw [← exp_add]
  exact (exp_le_exp.mpr (show log C + -c * x ^ kappa ≤ -(2*(c/4*x^kappa)) by
    linarith only [(div_le_iff₀ hc).mp hx])).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

private theorem loss_bound {g c d : ℝ} (hg : 0 < g) (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, ∀ u, x^(-(kappa/4)) ≤ u →
      d*(log x)^kappa ≤ g*u*(g*u*(c/4*x^kappa)/2) := by
  have hk := kappa_pos
  filter_upwards [eventually_ge_atTop (1:ℝ), (isLittleO_log_rpow_rpow_atTop kappa
    (show 0 < kappa/2 by positivity)).bound (show 0 < (g*g*c/8)/d by positivity)] with x hx h u hu
  have hx' : 0 < x := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (log_nonneg hx) _),
    abs_of_nonneg (rpow_nonneg hx'.le _),div_mul_eq_mul_div,le_div_iff₀ hd] at h
  rw [mul_comm d]
  refine h.trans ?_
  have he : x^(kappa/2) = x^(-(kappa/4)) * (x^(-(kappa/4)) * x^kappa) := by
    rw [← rpow_add hx',← rpow_add hx']
    congr 1
    ring
  rw [he]
  have hp := rpow_pos_of_pos hx' (-(kappa/4))
  have hm := mul_le_mul_of_nonneg_right (mul_self_le_mul_self hp.le hu)
    (show 0 ≤ g*g*c/8*x^kappa by positivity)
  linarith only [hm]

structure Choice (D T δ C c d u₀ x : ℝ) (n : ℕ) : Prop where
  window : Window D T δ (n*δ) (c/4*x^kappa)
  short : 2*(n*δ) ≤ u₀
  start : C * modulus c x ≤ 8*exp (-(2*(c/4*x^kappa)))
  finish : loss D T (n*δ) (c/4*x^kappa) ≤ 8 * modulus (shrink d) (log x)
  boundary : ∀ v, 0 < v → v ≤ 2*(n*δ) → modulus d (-log v) ≤ modulus (shrink d) (log x)

theorem choose_regulator {D T u₀ C c d p : ℝ}
    (hD : 0 < D) (ht : 0 ≤ T) (hu₀ : 0 < u₀)
    (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hp : 0 < p) :
    ∀ᶠ x : ℝ in atTop, ∀ δ, 0 < δ → δ ≤ exp (-p*x) →
      ∃ n, Choice D T δ C c d u₀ x n := by
  have hk := kappa_pos
  let g := gain D T
  have hg : 0 < g := gain_pos hD ht
  have hlim := tendsto_rpow_neg_atTop (show 0 < kappa/4 by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),grid_fine hp hc,start_bound hC hc,
    loss_bound hg hc (shrink_pos hd),hlim.eventually (ge_mem_nhds (half_pos hD)),
    hlim.eventually (ge_mem_nhds (show 0 < u₀/4 by positivity)),
    hlim.eventually (ge_mem_nhds (show 0 < 1/(2*g) by positivity)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (8*log 4/kappa)),
    (tendsto_rpow_atTop hk).eventually (eventually_ge_atTop (4/c)),
    (tendsto_rpow_atTop (show 0 < 3*kappa/4 by positivity)).eventually
      (eventually_ge_atTop (8/(g*c)))] with x hx hf hstart hl hD' hu₀' hg' hlog hb hbig δ hδ hδ'
  have hx' := zero_lt_one.trans_le hx
  let r := x^(-(kappa/4))
  let B := c/4*x^kappa
  have hr : 0 < r := rpow_pos_of_pos hx' _
  have hB : 1 ≤ B := by unfold B; linarith only [(div_le_iff₀ hc).mp hb]
  have hf' : 16*δ ≤ r*exp (-B) := (mul_le_mul_of_nonneg_left hδ' (by norm_num)).trans hf
  obtain ⟨_,⟨n,rfl⟩,_,hn,hn'⟩ := grid_floor hδ (show 0 ≤ 2*r by positivity)
  have hu : r ≤ n*δ := by
    have hh := hf'.trans (mul_le_of_le_one_right hr.le (exp_le_one_iff.mpr (by linarith)))
    linarith
  have hbig' : 2 ≤ g*r*B := by
    have he : x^(3*kappa/4) = r*x^kappa := by
      unfold r
      rw [← rpow_add hx']
      congr 1
      ring
    rw [he] at hbig
    unfold B
    linarith only [(div_le_iff₀ (mul_pos hg hc)).mp hbig]
  change r ≤ _ at hD' hu₀' hg'
  refine ⟨n,⟨hr.trans_le hu,by linarith,ht,hB,hδ,
    hf'.trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le),?_,
    hbig'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hg.le)
      (zero_le_one.trans hB))⟩,by linarith,hstart,?_,?_⟩
  · change g * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hn hg.le,(le_div_iff₀ (by positivity)).mp hg']
  · rw [modulus,neg_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (hl _ hu))) (by norm_num)
  intro v hv hv'
  have hv'' : kappa/8 * log x ≤ -log v := by
    have hv₁ := log_le_log hv (show v ≤ 4*r by linarith)
    rw [log_mul (by norm_num) hr.ne',show log r = _ from log_rpow hx' (-(kappa/4))] at hv₁
    linarith only [hv₁,(div_le_iff₀ hk).mp hlog]
  have ha := rpow_le_rpow (mul_nonneg (by positivity) (log_nonneg hx)) hv'' hk.le
  rw [mul_rpow (by positivity) (log_nonneg hx)] at ha
  unfold modulus shrink
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ha hd.le])

end KS.RealTime
