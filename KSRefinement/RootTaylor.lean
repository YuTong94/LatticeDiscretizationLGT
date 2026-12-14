import KSRefinement.LoopDegree
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor's theorem on a localized gauge segment

The data concern a single root and one order of the classical or
loop energy. The segment parameter runs from zero to one. All tensors
have the factorial normalization of (2).
-/
noncomputable section
namespace KS.Trial
open Real Finset Block Axial
open Cover (Site)

def segmentJet (f : ℝ → ℝ) (k : ℕ) :=
  (k.factorial:ℝ)⁻¹ * iteratedDerivWithin k f (Set.Icc 0 1) 0

theorem segment_bound {f : ℝ → ℝ} {n : ℕ} {C : ℝ}
    (hf : ContDiffOn ℝ (↑n + 1) f (Set.Icc 0 1))
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, |iteratedDerivWithin (n+1) f (Set.Icc 0 1) u| ≤ C) :
    |f 1 - ∑ k ∈ range (n+1), segmentJet f k| ≤ C := by
  have hc := (abs_nonneg _).trans (hb 0 ⟨le_rfl,zero_le_one⟩)
  have h := taylor_mean_remainder_bound (n := n) (C := C) zero_le_one hf
    (Set.right_mem_Icc.mpr zero_le_one) (fun u hu => (Real.norm_eq_abs _).trans_le (hb u hu))
  simp only [Real.norm_eq_abs,taylor_within_apply,sub_zero,one_pow,mul_one,smul_eq_mul] at h
  exact h.trans (div_le_self hc (by exact_mod_cast Nat.factorial_pos n))

variable {μ t D B F a : ℝ} {U : Links} {z : Site} {v : Jets} {ℓ : ℕ}

/-- A local segment for one energy. The value at zero is allowed to
depend on the root and the order. The error in localization and the
tensor cutoff can have different rates. -/
structure Segment (μ t D : ℝ) (U : Links) (v : Jets) (z : Site)
    (ℓ : ℕ) (F a : ℝ) where
  R : ℝ
  ν : ℝ
  f : ℝ → ℝ
  radius : 6*|log t| ≤ μ*R
  local_radius : 6*|log t| ≤ ν*R
  localize : |F - f 1| ≤ D * exp (-ν*R)
  smooth : ContDiffOn ℝ (↑(cap ℓ) + 1) f (Set.Icc 0 1)
  value : f 0 = a
  coefficients : ∀ k ∈ range (cap ℓ + 1), k ≠ 0 →
    segmentJet f k = nearTerm μ R U v z ℓ k
  derivative : ∀ u ∈ Set.Icc (0:ℝ) 1,
    |iteratedDerivWithin (cap ℓ + 1) f (Set.Icc 0 1) u| ≤ D * displacement t^(13-2*ℓ)

namespace Segment
variable (s : Segment μ t D U v z ℓ F a)

include s in
theorem polynomial :
    ∑ k ∈ range (cap ℓ + 1), segmentJet s.f k =
      a + ∑ k ∈ range (cap ℓ + 1), nearTerm μ s.R U v z ℓ k := by
  rw [sum_range_succ', sum_range_succ' (fun k => nearTerm μ s.R U v z ℓ k)]
  have h₀ : segmentJet s.f 0 = a := by simp [segmentJet,s.value]
  have hn : nearTerm μ s.R U v z ℓ 0 = 0 := by simp [nearTerm,entryAt]
  rw [h₀,hn,add_zero,add_comm]
  congr 1
  apply sum_congr rfl
  intro k hk
  exact s.coefficients (k+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hk))) (by omega)

include s in
theorem tail (hm : 0 < μ) (ht : 0 < t) (hb : 0 ≤ B) (hv : JetBound v B) :
    |(∑ k ∈ range (cap ℓ+1), nearTerm μ s.R U v z ℓ k) -
      ∑ k ∈ range (cap ℓ+1), wholeTerm μ U v z ℓ k| ≤ 13*B*t^6 := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ =>
    (restore_term (R := s.R) hm hb hv U z ℓ k).trans
      (mul_le_mul_of_nonneg_left (exponential_tail ht s.radius) hb)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
  have h : ((cap ℓ+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show cap ℓ+1 ≤ 13 by unfold cap; omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hb) (by positivity)

def loopCost (D B : ℝ) := D + D*(10000:ℝ)^13 + 13*B

theorem loopCost_nonneg (hd : 0 ≤ D) (hb : 0 ≤ B) : 0 ≤ loopCost D B := by
  unfold loopCost
  positivity

include s in
theorem error (hm : 0 < μ) (ht : 0 < t) (hu : t ≤ 1) (hd : 0 ≤ D)
    (hb : 0 ≤ B) (hv : JetBound v B) (he : ℓ ≤ 5) :
    |loopFactor t ℓ * (F-a) - loopFactor t ℓ * ∑ k ∈ range (cap ℓ + 1), wholeTerm μ U v z ℓ k| ≤
      loopCost D B * t^5 := by
  have h₁ := s.localize.trans (mul_le_mul_of_nonneg_left (exponential_tail ht s.local_radius) hd)
  have h₂ := segment_bound s.smooth s.derivative
  rw [s.polynomial] at h₂
  have h₃ := s.tail hm ht hb hv
  have hp : 0 ≤ loopFactor t ℓ := by unfold loopFactor; positivity
  rw [← mul_sub,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)) hp).trans ?_
  · rw [abs_le]
    constructor <;> linarith only [(abs_le.mp (le_refl |F - s.f 1|)),
      (abs_le.mp (le_refl |s.f 1 - (a + ∑ k ∈ range (cap ℓ+1), nearTerm μ s.R U v z ℓ k)|)),
      (abs_le.mp (le_refl |(∑ k ∈ range (cap ℓ+1), nearTerm μ s.R U v z ℓ k) -
        ∑ k ∈ range (cap ℓ+1), wholeTerm μ U v z ℓ k|))]
  · simp only [mul_add,mul_left_comm (loopFactor t ℓ)]
    refine le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (priced_tail ht hu ℓ) hd)
      (mul_le_mul_of_nonneg_left (first_omission ht hu he) hd))
      (mul_le_mul_of_nonneg_left (priced_tail ht hu ℓ) (mul_nonneg (by norm_num) hb))) ?_
    exact le_of_eq (by unfold loopCost; ring)

end Segment
end KS.Trial
