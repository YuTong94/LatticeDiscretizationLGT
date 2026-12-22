import KSRefinement.HeatContraction

/-!
# Reality and pointwise positivity of the heat kernel

At a fixed row use as test data the negative part of the real part
plus i times the imaginary part. The real part of the integrand is
nonpositive. Its integral is nonnegative by the parabolic principle,
so both defects vanish everywhere by Haar support.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson MeasureTheory ComplexConjugate

private def probe (z : ℂ) : ℂ := ⟨max 0 (-z.re),z.im⟩

private theorem probe_cont : Continuous probe := by
  have h : probe = fun z : ℂ => (max 0 (-z.re) : ℝ) + (z.im : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [probe]
  rw [h]
  fun_prop

private theorem probe_le (z : ℂ) : (z * probe z).re ≤ 0 := by
  change z.re * max 0 (-z.re) - z.im*z.im ≤ 0
  rcases le_total 0 z.re with h|h
  · rw [max_eq_left (neg_nonpos.mpr h),mul_zero]
    linarith [sq_nonneg z.im]
  rw [max_eq_right (neg_nonneg.mpr h)]
  nlinarith [sq_nonneg z.im,sq_nonneg z.re]

private theorem probe_zero {z : ℂ} (h : (z * probe z).re = 0) :
    0 ≤ z.re ∧ z.im = 0 := by
  change z.re * max 0 (-z.re) - z.im*z.im = 0 at h
  by_cases hz : 0 ≤ z.re
  · rw [max_eq_left (neg_nonpos.mpr hz),mul_zero] at h
    exact ⟨hz,by nlinarith⟩
  rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge hz))] at h
  nlinarith [sq_nonneg z.im,sq_pos_of_neg (lt_of_not_ge hz)]

variable {N : ℕ} [NeZero N]

theorem row_positive (k : CF N) (h : ∀ f : CF N, (∀ V, 0 ≤ (f V).re) →
    0 ≤ (avg N (k*f)).re) (V : Config N) : 0 ≤ (k V).re ∧ (k V).im = 0 := by
  let f : CF N := ⟨probe ∘ k,probe_cont.comp k.continuous⟩
  have h₀ := h f (fun V => le_max_left _ _)
  apply probe_zero
  by_contra hn
  let r := fun V => -((k*f) V).re
  have hc : Continuous r := (Complex.continuous_re.comp (k*f).continuous).neg
  have hpos : 0 < ∫ W, r W ∂spatialHaar N :=
    hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
      (fun W => neg_nonneg.mpr (probe_le (k W))) (x := V) (neg_ne_zero.mpr hn)
  rw [avg_eq] at h₀
  have hr : (∫ W, ((k*f) W).re ∂spatialHaar N) = (∫ W, (k*f) W ∂spatialHaar N).re :=
    integral_re (intCF (k*f))
  unfold r at hpos
  rw [integral_neg,hr] at hpos
  exact (not_lt_of_ge (neg_nonpos.mpr h₀)) hpos

namespace Family
variable {G a t : ℝ} {hG : 0 < G} (B : Family N hG a)

def k (t : ℝ) : SlabKernel N := fun U V => (B.K t (U,V)).re

theorem continuous_k (t : ℝ) : Continuous (Function.uncurry (B.k t)) :=
  Complex.continuous_re.comp (B.K t).continuous

theorem nonnegative_real (ht : 0 < t) (U V : Config N) :
    0 ≤ B.k t U V ∧ (B.K t (U,V)).im = 0 := by
  apply row_positive ((B.K t).curry U) _ V
  intro f hf
  have h := B.positive ht.le hf U
  rw [B.at_pos ht,Kernel.apply] at h
  exact h

theorem nonnegative (ht : 0 < t) (U V : Config N) : 0 ≤ B.k t U V :=
  (B.nonnegative_real ht U V).1

theorem real_k (ht : 0 < t) (U V : Config N) : (B.k t U V : ℂ) = B.K t (U,V) := by
  apply Complex.ext
  · rfl
  · exact (B.nonnegative_real ht U V).2.symm

theorem symmetric (ht : 0 < t) (U V : Config N) : B.k t U V = B.k t V U := by
  unfold k
  rw [B.hermitian ht U V,Complex.conj_re]

theorem evolution (ht : 0 ≤ t) (f : CF N) (U : Config N) :
    evolve B.k f t U = B.S t f U := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [evolve]
  rw [evolve,ite_eq_right ht.ne',B.action ht]
  exact integral_congr_ae (ae_of_all _ fun V => by dsimp only; rw [B.real_k ht])

end Family
end KS.Hamiltonian.Poly
