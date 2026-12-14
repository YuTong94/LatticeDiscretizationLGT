import KSRefinement.ElectricEnvelope

/-!
# Convex averaging of the magnetic insertions

Move the full potential weight onto a single slice, averaged
over its possible locations. All coefficients are nonnegative.
The averaging estimate is independent of the subdivision count.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real MeasureTheory Function Micro Finset

variable {N : ℕ} [NeZero N] {G a h s t : ℝ} {hG : 0 < G}
  (P : Family N hG 0)

theorem scalar_re (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re = r*z.re := by simp [Complex.mul_re]

theorem damp_re (G a t : ℝ) (U : Config N) : (damping N G a t U).re = damp G a t U := rfl

theorem damp_jensen (G a h : ℝ) (j : ℕ) (U V : Config N) :
    (j+1:ℝ) * damp G a h U * damp G a (j*h) V ≤
    damp G a ((j+1)*h) U + (j:ℝ) * damp G a ((j+1)*h) V := by
  unfold damp
  rw [mul_assoc,← Real.exp_add]
  convert exp_weighted (Nat.cast_nonneg (α := ℝ) j)
    (-h * potential G a U) (-h * potential G a V) using 1 <;> ring_nf

theorem damp_evolved (a h : ℝ) (hs : 0 ≤ s) (j : ℕ) (U : Config N) :
    (j+1:ℝ) * damp G a h U * (P.S s (damping N G a (j*h)) U).re ≤
    damp G a ((j+1)*h) U + (j:ℝ) * (P.S s (damping N G a ((j+1)*h)) U).re := by
  let c := (j+1:ℝ) * damp G a h U
  let d := damp G a ((j+1)*h) U
  have hh := P.monotone hs (f := (c:ℂ) • damping N G a (j*h))
    (g := (d:ℂ) • (1 : CF N) + ((j:ℝ):ℂ) • damping N G a ((j+1)*h))
    (fun V => by
      simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,
        smul_eq_mul,Complex.add_re,scalar_re,damp_re,mul_one,Complex.ofReal_re]
      exact damp_jensen _ _ _ _ _ _) U
  simp only [map_add,map_smul,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    smul_eq_mul,Complex.add_re,scalar_re,P.free_one hs,ContinuousMap.one_apply,
    mul_one,Complex.ofReal_re] at hh
  exact hh

theorem evolve_sum (hh : 0 ≤ h) {f g : CF N} (j : ℕ)
    (h₀ : ∀ V, (j:ℝ) * (f V).re ≤ ∑ i ∈ range j, (P.S (i*h) g V).re) (U : Config N) :
    (j:ℝ) * (P.S h f U).re ≤ ∑ i ∈ range j, (P.S ((i+1)*h) g U).re := by
  have he (i : ℕ) : P.S h (P.S (i*h) g) = P.S ((i+1)*h) g := by
    rw [add_mul,one_mul,add_comm,P.semigroup hh (by positivity : 0 ≤ i*h)]
    rfl
  have ha := P.monotone hh (f := ((j:ℝ):ℂ) • f)
    (g := ∑ i ∈ range j, P.S (i*h) g) (fun V => by
      simp only [ContinuousMap.smul_apply,smul_eq_mul,scalar_re,ContinuousMap.sum_apply,Complex.re_sum]
      exact h₀ V) U
  simp only [map_sum,map_smul,ContinuousMap.smul_apply,smul_eq_mul,scalar_re,
    ContinuousMap.sum_apply,Complex.re_sum,he] at ha
  exact ha

theorem average_step (a : ℝ) (hh : 0 ≤ h) {j : ℕ} (hj : 0 < j) (U : Config N) :
    (j:ℝ) * (((P.alternate a h)^[j] 1) U).re ≤
      ∑ i ∈ range j, (P.S (i*h) (damping N G a (j*h)) U).re := by
  induction j,hj using Nat.le_induction generalizing U with
  | base =>
    simp only [iterate_one,alternate_apply,P.free_one hh,ContinuousMap.one_apply,mul_one,
      Complex.ofReal_re,sum_range_one,Nat.cast_zero,zero_mul,initial,damp_re,Nat.cast_one,one_mul]
    exact le_rfl
  | succ j hj ih =>
    have hj' : 0 < (j:ℝ) := by positivity
    have hc := mul_le_mul_of_nonneg_left (P.evolve_sum hh j ih U)
      (show 0 ≤ (j+1:ℝ) * damp G a h U from mul_nonneg (by positivity) (damp_pos _ _ _ _).le)
    rw [Finset.mul_sum] at hc
    have h₁ := hc.trans (Finset.sum_le_sum fun i _ =>
      P.damp_evolved a h (by positivity : 0 ≤ (i+1:ℝ)*h) j U)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum] at h₁
    rw [iterate_succ_apply',alternate_apply,scalar_re,Nat.cast_succ,
      sum_range_succ',Nat.cast_zero,zero_mul,initial,damp_re]
    simp only [Nat.cast_succ]
    exact le_of_mul_le_mul_left (by linarith only [h₁]) hj'

end KS.Hamiltonian.Poly.Family
