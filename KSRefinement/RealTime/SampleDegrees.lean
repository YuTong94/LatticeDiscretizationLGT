import KSRefinement.RealTime.SampleError

/-!
# Choosing the sample counts from the inside out

The first count chosen, floor(x^(κ/2)), is the last one used. For each
preceding pair replace x by the logarithm of the count just chosen.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Filter Topology

def degree (x : ℝ) := ⌊x^(kappa/2)⌋₊

def argument : ℕ → ℝ → ℝ
  | 0, x => x
  | q+1, x => log (degree (argument q x))

def degrees : ℕ → ℝ → List ℕ
  | 0, _ => []
  | q+1, x => degree (argument q x) :: degrees q x

theorem degrees_length (q : ℕ) (x : ℝ) : (degrees q x).length = q := by
  induction q <;> simp_all [degrees]

theorem degree_top : Tendsto degree atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (half_pos kappa_pos))

theorem argument_top (q : ℕ) : Tendsto (argument q) atTop atTop := by
  induction q with
  | zero => exact tendsto_id
  | succ q ih =>
    exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (degree_top.comp ih))

theorem degree_le {x : ℝ} (hx : 1 ≤ x) : (degree x:ℝ) ≤ x^(kappa/2) ∧ x^(kappa/2) ≤ x := by
  have hk := kappa_lt_one
  exact ⟨Nat.floor_le (rpow_nonneg (zero_le_one.trans hx) _),
    (rpow_le_rpow_of_exponent_le hx (by linarith : kappa/2 ≤ 1)).trans_eq (rpow_one _)⟩

theorem argument_le (q : ℕ) : ∀ᶠ x : ℝ in atTop, argument q x ≤ x := by
  induction q with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ q ih =>
    filter_upwards [ih,(argument_top q).eventually (eventually_ge_atTop 1),
      (degree_top.comp (argument_top q)).eventually (eventually_gt_atTop 0)] with x h hx hn
    have h₀ := log_le_sub_one_of_pos
      (Nat.cast_pos.mpr (show 0 < degree (argument q x) from hn) : (0:ℝ) < _)
    obtain ⟨ha,hb⟩ := degree_le hx
    rw [argument]
    linarith

private theorem degree_log :
    ∀ᶠ x : ℝ in atTop, kappa/4 * log x ≤ log (degree x) := by
  have hk := kappa_pos
  filter_upwards [eventually_gt_atTop (0:ℝ),degree_top.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (4*log 2/kappa))] with x hx hn hl
  have h : (1:ℝ) ≤ degree x := by exact_mod_cast hn
  have hm : x^(kappa/2) ≤ 2*(degree x:ℝ) := by
    linarith only [h,show x^(kappa/2) < (degree x:ℝ)+1 from Nat.lt_floor_add_one _]
  have he := log_le_log (by positivity) hm
  rw [log_rpow hx,log_mul (by norm_num) (zero_lt_one.trans_le h).ne'] at he
  linarith only [he,(div_le_iff₀ hk).mp hl]

theorem argument_lower (q : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x : ℝ in atTop, a*logs q x ≤ argument q x := by
  induction q with
  | zero => exact ⟨1,zero_lt_one,Eventually.of_forall fun _ => (one_mul _).le⟩
  | succ q ih =>
    obtain ⟨a,ha,h⟩ := ih
    have hk := kappa_pos
    refine ⟨kappa/8,by positivity,?_⟩
    filter_upwards [h,(argument_top q).eventually degree_log,
      (logs_top q).eventually (eventually_gt_atTop 0),
      (logs_top (q+1)).eventually (eventually_ge_atTop (-2*log a))] with x hx hn hl hg
    have he := log_le_log (mul_pos ha hl) hx
    rw [log_mul ha.ne' hl.ne'] at he
    rw [logs_succ] at hg
    rw [logs_succ,argument]
    linarith only [hn,mul_le_mul_of_nonneg_left he hk.le,mul_le_mul_of_nonneg_left hg hk.le]

theorem degrees_fit (q n₀ : ℕ) {p D : ℝ} (hp : 0 < p) (hD : 0 < D) :
    ∀ᶠ x : ℝ in atTop, ∀ δ, 0 < δ → δ ≤ exp (-p*x) →
      ∀ n ∈ degrees q x, n₀ ≤ n ∧ n*δ ≤ resolution D := by
  induction q with
  | zero => simp [degrees]
  | succ q ih =>
    have hr := resolution_pos hD
    filter_upwards [ih,argument_le q,(argument_top q).eventually (eventually_ge_atTop 1),
      (degree_top.comp (argument_top q)).eventually (eventually_ge_atTop n₀),
      log_eventually_le (half_pos hp),eventually_gt_atTop (0:ℝ),
      eventually_ge_atTop (-2*log (resolution D)/p)] with x h hl hx hn he hx' ht δ hδ hf n hmem
    rw [degrees,List.mem_cons] at hmem
    rcases hmem with rfl|hmem
    · refine ⟨hn,?_⟩
      obtain ⟨ha,hb⟩ := degree_le hx
      refine (mul_le_mul ((ha.trans hb).trans hl) hf hδ.le hx'.le).trans ?_
      rw [← log_le_log_iff (by positivity) hr,log_mul hx'.ne' (exp_pos _).ne',log_exp]
      linarith only [he,(div_le_iff₀ hp).mp ht]
    exact h _ hδ hf _ hmem

end KS.RealTime.Sampling
