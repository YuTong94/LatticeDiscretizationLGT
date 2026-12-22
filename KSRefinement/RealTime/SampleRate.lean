import KSRefinement.RealTime.SampleDegrees

/-!
# The iterated logarithms by the common-sample proof

This gives the same comparison as `KS.RealTime.ordered` by first proving
(12) and (13) and then using the backward choice of degrees in §6.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Filter Topology
variable {C c d K D T u₀ p : ℝ}

private theorem absorbed (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop,
      exp (82*degree x) * modulus c x ≤ modulus d (log (degree x)) := by
  have hk := kappa_pos
  filter_upwards [eventually_ge_atTop (1:ℝ),degree_top.eventually (eventually_ge_atTop 1),
    scaled_power_le (A := 82) (show kappa/2 < kappa by linarith) (half_pos hc),
    (isLittleO_log_rpow_rpow_atTop kappa hk).bound (div_pos (half_pos hc) hd)]
    with x hx hn hg ht
  have h₀ : (1:ℝ) ≤ degree x := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := degree_le hx
  have hl := rpow_le_rpow (log_nonneg h₀)
    (log_le_log (zero_lt_one.trans_le h₀) (h₁.trans h₂)) hk.le
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (log_nonneg hx) _),
    abs_of_nonneg (rpow_nonneg (zero_le_one.trans hx) _),div_mul_eq_mul_div,
    le_div_iff₀ hd] at ht
  rw [modulus,modulus,← exp_add,exp_le_exp]
  linarith only [hg,h₁,ht,mul_le_mul_of_nonneg_left hl hd.le]

private theorem total_at (q : ℕ) (hC : 0 < C) (hc : 0 < c) (hk : 0 ≤ K) (hd : 0 < d) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ᶠ x : ℝ in atTop,
      total K d (C*modulus c x) (degrees q x) ≤ A*modulus b (argument q x) := by
  induction q with
  | zero => exact ⟨C,c,hC,hc,Eventually.of_forall fun _ => (total_nil ..).le⟩
  | succ q ih =>
    obtain ⟨A,b,ha,hb,h⟩ := ih
    have hb' := boundaryRate_pos hd
    refine ⟨6*(K+6)+A,boundaryRate d,by positivity,hb',?_⟩
    filter_upwards [h,(argument_top q).eventually (absorbed hb hb')] with x hx he
    rw [degrees,total_cons,argument,eta,add_mul _ A,mul_assoc]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he ha.le

theorem total_bound (q : ℕ) (hC : 0 < C) (hc : 0 < c) (hk : 0 ≤ K) (hd : 0 < d) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ᶠ x : ℝ in atTop,
      total K d (C*modulus c x) (degrees q x) ≤ A*modulus b (logs q x) := by
  obtain ⟨A,b,ha,hb,h⟩ := total_at q hC hc hk hd
  obtain ⟨a,ha',hl⟩ := argument_lower q
  refine ⟨A,b*a^kappa,ha,by positivity,?_⟩
  filter_upwards [h,hl,(logs_top q).eventually (eventually_ge_atTop 0)] with x hx he hp
  have hpow := rpow_le_rpow (mul_nonneg ha'.le hp) he kappa_pos.le
  rw [mul_rpow ha'.le hp] at hpow
  exact hx.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hpow hb.le])) ha.le)

/-- General comparison by the shared linear combinations in (12)–(13). -/
theorem ordered_samples (α : Type) (m : ℕ)
    (hD : 0 < D) (ht : 0 ≤ T) (hu₀ : 0 < u₀)
    (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hK : 0 ≤ K) (hp : 0 < p) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (δ : ℝ) (S P : System α), 0 < δ → δ ≤ exp (-p*x) →
      Data S P m D δ K d u₀ (C*modulus c x) →
      ∀ l : List (α × ℝ), l.length = m → InWindow T l →
        ‖S.correlation l - P.correlation l‖ ≤ A*modulus b (logs (m/2) x) := by
  obtain ⟨A,b,ha,hb,h⟩ := total_bound (m/2) hC hc hK hd
  obtain ⟨n₀,he⟩ := total_error hD ht hK hd hu₀
  refine ⟨A,b,ha,hb,?_⟩
  filter_upwards [h,degrees_fit (m/2) n₀ hp hD] with x hx hf δ S P hδ hδ' H l hm hl
  exact (he _ hδ (mul_nonneg hC.le (exp_pos _).le) (hf δ hδ hδ') S P m
    (degrees_length _ _) H l hm hl).trans hx

end KS.RealTime.Sampling
