import KSRefinement.HeatJensen

/-!
# Suppression of spatial energy in a full slab

After averaging the location of the magnetic insertion, compare
the two spatial energies by the chordal displacement. The exponential
moment of that displacement is uniform in the insertion time.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real MeasureTheory Function Micro Finset Set Filter

variable {N : ℕ} [NeZero N] {G a r t s C : ℝ} {hG : 0 < G}
  (B : Family N hG a) (P : Family N hG 0)

theorem step_average (a : ℝ) (ht : 0 < t) (U : Config N)
    (hb : ∀ s ∈ Icc 0 t, (P.S s (damping N G a t) U).re ≤ C) (j : ℕ) :
    (((P.alternate a (stepTime t j))^[j+1] 1) U).re ≤ C := by
  have hp := stepTime_pos ht j
  have h := P.average_step a hp.le (Nat.succ_pos j) U
  rw [stepTime_mul] at h
  have hh (i : ℕ) (hi : i ∈ range (j+1)) : i*stepTime t j ∈ Icc 0 t :=
    ⟨by positivity,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (mem_range.mp hi).le) hp.le).trans_eq (stepTime_mul t j)⟩
  have he := h.trans (Finset.sum_le_sum fun i hi => hb _ (hh i hi))
  rw [sum_const,card_range,nsmul_eq_mul] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem survival (ht : 0 < t) (U : Config N)
    (hb : ∀ s ∈ Icc 0 t, (P.S s (damping N G a t) U).re ≤ C) :
    (B.S t 1 U).re ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨j,hj⟩ := (B.global_error P ht hε).exists
  have h := (Complex.abs_re_le_norm _).trans (((B.S t 1 -
    (P.alternate a (stepTime t j))^[j+1] 1).norm_coe_le_norm U).trans (hj 1))
  rw [ContinuousMap.sub_apply,Complex.sub_re,norm_one,mul_one] at h
  linarith only [(abs_le.mp h).2,P.step_average a ht U hb j]

theorem damp_shift (hr : 0 ≤ r) (hv : 2*r ≤ t*(4/(G*a^2))) (U V : Config N) :
    damp G a t V ≤ exp (-(r*energy U)) * exp (16*r*shiftCost U V) := by
  rw [damp,potential,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hv (energy_nonneg V),
    mul_le_mul_of_nonneg_left (energy_le U V) hr]

theorem mean_damping (U : Config N) (hs : s ∈ Icc 0 t) (hr : 0 ≤ r)
    (hv : 2*r ≤ t*(4/(G*a^2))) (hc : 16*r*(G*t) ≤ 1/2) :
    (P.S s (damping N G a t) U).re ≤ exp (-(r*energy U)) * 2^edges N := by
  rcases hs.1.eq_or_lt with rfl|hp
  · rw [initial,damp_re]
    have h := damp_shift hr hv U U
    rw [shift_self,mul_zero,exp_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (exp_pos _).le)
  have hh := mul_le_mul_of_nonneg_left (P.shift_tail hp (show 0 ≤ 16*r by positivity)
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.2 hG.le)
      (by positivity)) hc) U) (exp_pos (-(r*energy U))).le
  rw [P.action_real hp]
  rw [← integral_const_mul] at hh
  have hi (f : Config N → ℝ) (hf : Continuous f) :
      Integrable (fun V => P.k s U V * f V) (spatialHaar N) :=
    ((P.continuous_row s U).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact le_trans (integral_mono (hi _ (Complex.continuous_re.comp (damping N G a t).continuous))
    ((hi _ (expShift U (16*r))).const_mul _) (fun V => by
      dsimp only
      rw [damp_re,mul_left_comm (exp _)]
      exact mul_le_mul_of_nonneg_left (damp_shift hr hv U V) (P.nonnegative hp _ _))) hh

theorem survival_bound (ht : 0 < t) (U : Config N) (hr : 0 ≤ r)
    (hv : 2*r ≤ t*(4/(G*a^2))) (hc : 16*r*(G*t) ≤ 1/2) :
    (B.S t 1 U).re ≤ exp (-(r*energy U)) * 2^edges N := by
  obtain ⟨Q⟩ := family N hG 0
  exact B.survival Q ht U (fun _ hs => Q.mean_damping U hs hr hv hc)

end KS.Hamiltonian.Poly.Family
