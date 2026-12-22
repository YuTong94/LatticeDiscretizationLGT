import KSRefinement.FreeBond

/-!
# Control of a cutoff error after convolution with the exact kernel

A pointwise comparison after changing one bond suffices. The auxiliary
free copy tests near the terminal link and costs at most a factor two.
No product of volume-dependent lower bounds is used.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}
namespace Family
variable (B : Family N hG a) (P : Family N hG 0)

open Bond
variable {f g : Config N → ℝ} {C : ℝ}

theorem collar (ht : 0 < t) (U : Config N) (e : Link N) (hr : 2*(G*t) ≤ r)
    (hf : Continuous f) (hg : Continuous g) (hf' : ∀ V, 0 ≤ f V) (hg' : ∀ V, 0 ≤ g V)
    (hc : 0 ≤ C)
    (hm : ∀ V W : Config N, Axial.cost ((U e.1 e.2)⁻¹ * W e.1 e.2) ≤ r →
      g V ≤ C * f (take e V W)) :
    (∫ V, B.k t U V * g V ∂spatialHaar N) ≤
      2 * (exp (t*(16/(G*a^2))) * C) * (∫ V, B.k t U V * f V ∂spatialHaar N) := by
  let P := (family N hG 0).some
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  let D := exp (t*(16/(G*a^2)))
  have hD : 0 ≤ D := (exp_pos _).le
  have hk : Continuous (B.k t U) := (B.continuous_k t).comp (continuous_const.prodMk continuous_id)
  have hq : Continuous (P.k t U) := (P.continuous_k t).comp (continuous_const.prodMk continuous_id)
  have h (V W : Config N) : (B.k t U V * g V) * (P.k t U W * witness U e r W) ≤
      D*C * ((B.k t U (take e V W) * f (take e V W)) * P.k t U (take e W V)) := by
    have h₀ := (B.heat_exchange P ht e).change U V U W
    rw [Bond.same] at h₀
    have h₁ : g V * witness U e r W ≤ C * f (take e V W) := by
      unfold witness
      rcases le_total (Axial.cost ((U e.1 e.2)⁻¹ * W e.1 e.2)) r with hw|hw
      · exact (mul_le_of_le_one_right (hg' V)
          (sub_le_self _ (div_nonneg (Axial.cost_nonneg _) hp.le))).trans (hm V W hw)
      exact (mul_nonpos_of_nonneg_of_nonpos (hg' V)
        (sub_nonpos.mpr ((one_le_div hp).mpr hw))).trans (mul_nonneg hc (hf' _))
    rw [mul_mul_mul_comm]
    exact (mul_le_mul_of_nonneg_left h₁
      (mul_nonneg (B.nonnegative ht _ _) (P.nonnegative ht _ _))).trans
      ((mul_le_mul_of_nonneg_right h₀ (mul_nonneg hc (hf' _))).trans_eq (by unfold D; ring))
  have hn := Bond.integral e (hk.fun_mul hg) (hq.fun_mul (witness_cont U e r)) (hk.fun_mul hf) hq h
  rw [P.free_unit ht,mul_one] at hn
  have he := (mul_le_mul_of_nonneg_left (P.witness_lower ht U e hr)
    (integral_nonneg fun V => mul_nonneg (B.nonnegative ht U V) (hg' V))).trans hn
  unfold D at he
  linarith only [he]

end Family
end KS.Hamiltonian.Poly
