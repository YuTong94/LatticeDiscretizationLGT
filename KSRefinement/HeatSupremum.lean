import KSRefinement.ShiftTail

/-!
# A polynomial small-time bound from the inverse spectral moment

Only the two-link lattice will enter the final constant, irrespective
of the size of the spatial grid on which the free kernel acts.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real MeasureTheory Function Micro

variable {N : ℕ} [NeZero N] {G a t τ : ℝ} {hG : 0 < G}
  (B : Family N hG a) (Q : Family 1 hG 0)

theorem boltzmann {e : ℝ} (he : 0 ≤ e) (ht : 0 < t) (k d : ℕ) :
    exp (-t*e) * (1+e)^k ≤ exp t * ((k+d).factorial:ℝ) / t^(k+d) * (1 / (1+e)^d) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  have h := Real.pow_div_factorial_le_exp (t*(1+e)) (by positivity) (k+d)
  rw [div_le_iff₀ (by positivity),mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = exp (-t*e) * (t^(k+d) * (1+e)^(k+d)) := by ring
    _ ≤ exp (-t*e) * (exp (t*(1+e)) * ((k+d).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = _ := by rw [← mul_assoc,← exp_add,show -t*e+t*(1+e) = t by ring]

theorem kernel_sup (hτ : 0 < τ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ z : ℝ, 1 ≤ z → ‖B.K (τ/z)‖ ≤ C * z^(order N * 2 + order N) := by
  let f := fun i => 1 / (1+B.energy i)^order N
  let p := order N * 2 + order N
  have hf : Summable f := B.toBasis.summable_inverse (growth N hG a)
  let C := B.C^2 * (exp τ * (p.factorial:ℝ) / τ^p)
  refine ⟨max 1 (C * ∑' i, f i),le_max_left _ _,fun z hz => ?_⟩
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have ht := div_pos hτ hz'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  apply (B.series ht).norm_le_of_bounded ((hf.hasSum.mul_left C).mul_right _)
  intro i
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  have he := B.nonneg i
  have h := boltzmann he ht (order N * 2) (order N)
  calc
    _ ≤ exp (-(τ/z)*B.energy i) * (B.C^2 * (1+B.energy i)^(order N*2)) :=
      mul_le_mul_of_nonneg_left (B.term_le _) (exp_pos _).le
    _ = B.C^2 * (exp (-(τ/z)*B.energy i) * (1+B.energy i)^(order N*2)) := by ring
    _ ≤ B.C^2 * (exp (τ/z) * (p.factorial:ℝ) / (τ/z)^p * f i) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ B.C^2 * (exp τ * (p.factorial:ℝ) / (τ/z)^p * f i) := by
      have hi : 0 ≤ f i := by unfold f; positivity
      gcongr
      exact div_le_self hτ.le hz
    _ = C * f i * z^p := by
      unfold C
      rw [div_pow,div_div_eq_mul_div]
      ring

theorem single_le_kernel (t : ℝ) (u v : SU2) :
    Q.single t u v ≤ ‖Q.K t‖ := by
  have hc : Continuous (fun g => Q.k t (Single.both u 1) (Single.both v g)) :=
    (Q.continuous_k t).comp (continuous_const.prodMk
      (Single.both_cont.comp (continuous_const.prodMk continuous_id)))
  exact (integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _) (fun g => (le_abs_self _).trans (Q.k_bound _ _ _))).trans_eq
      (by simp)

end KS.Hamiltonian.Poly.Family
