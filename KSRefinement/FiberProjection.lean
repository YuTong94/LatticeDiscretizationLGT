import KSRefinement.FiberCoercivity

/-!
# Projection onto precisely the invisible scalar gauges

Project divergence onto the kernel of the tent row. This also identifies
the missing part and gives (G1) with no auxiliary splitting hypothesis.
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ} (hN : 0 < N) {θ : Momentum} (hθ : ∀ i, |θ i| ≤ π)

def gram (N : ℕ) (θ : Momentum) := ∑ m : Alias N, vertex N (shifted θ m)^2

def coefficient (N : ℕ) (θ : Momentum) : Scalar N →L[ℂ] ℂ := (gram N θ : ℂ)⁻¹ • M N θ

def P (N : ℕ) (θ : Momentum) : Scalar N →L[ℂ] Scalar N :=
  ContinuousLinearMap.id ℂ _ - (Mstar N θ).comp (coefficient N θ)

theorem gram_apply (θ : Momentum) (z : ℂ) :
    M N θ (Mstar N θ z) = (gram N θ:ℂ) * z := by
  rw [M_apply,gram,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun m _ => by rw [Mstar_apply,Complex.ofReal_pow,sq,mul_assoc]

theorem coefficient_apply (θ : Momentum) (v : Scalar N) :
    coefficient N θ v = (gram N θ:ℂ)⁻¹ * M N θ v := rfl

theorem P_apply (θ : Momentum) (v : Scalar N) :
    P N θ v = v - Mstar N θ (coefficient N θ v) := rfl

theorem P_split (θ : Momentum) (v : Scalar N) :
    v = Mstar N θ (coefficient N θ v) + P N θ v := by rw [P_apply,add_sub_cancel]

theorem P_fix {v : Scalar N} (hv : M N θ v = 0) : P N θ v = v := by
  simp only [P_apply,coefficient_apply,hv,mul_zero,map_zero,sub_zero]

theorem P_orthogonal {v : Scalar N} (hv : M N θ v = 0) (w : Scalar N) :
    ⟪v,P N θ w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [P_apply,inner_sub_right,← vertex_adjoint,hv,inner_zero_left,sub_zero]

include hN hθ

theorem gram_pos : 0 < gram N θ :=
  lt_of_lt_of_le (by positivity) (vertex_gram hN hθ).1

theorem P_ker (v : Scalar N) : M N θ (P N θ v) = 0 := by
  have hh : (gram N θ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gram_pos hN hθ).ne'
  rw [P_apply,map_sub,gram_apply,coefficient_apply,mul_inv_cancel_left₀ hh,sub_self]

theorem P_idem (v : Scalar N) : P N θ (P N θ v) = P N θ v := P_fix (P_ker hN hθ v)

theorem P_diag (v : Scalar N) : ⟪P N θ v,v⟫_ℂ = (‖P N θ v‖:ℂ)^2 := by
  rw [← P_orthogonal (P_ker hN hθ v),inner_self_eq_norm_sq_to_K]
  rfl

theorem P_selfadjoint (v w : Scalar N) : ⟪P N θ v,w⟫_ℂ = ⟪v,P N θ w⟫_ℂ := by
  rw [← P_orthogonal (P_ker hN hθ v),← inner_conj_symm, P_orthogonal (P_ker hN hθ w),
    inner_conj_symm]

theorem P_bound (v : Scalar N) : ‖P N θ v‖ ≤ ‖v‖ := by
  by_cases h : P N θ v = 0
  · simp [h]
  have hh := norm_inner_le_norm (𝕜 := ℂ) (P N θ v) v
  rw [P_diag hN hθ,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),sq] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr h)

/-- The three terms on the right are the face, projected divergence,
and prescribed coarse link terms of (G1). -/
theorem G1 (x : Links N) :
    ‖x‖^2 + energy θ x ≤ ellipticity *
      (‖curl N θ x‖^2 + ‖P N θ (divergence N θ x)‖^2 + ‖L N θ x‖^2) :=
  estimate hN hθ (P_split _ _)

omit hθ in
theorem G1_sum {I : Type} (s : Finset I) (φ : I → Momentum) (x : I → Links N)
    (hf : ∀ i ∈ s, ∀ j, |φ i j| ≤ π) :
    ∑ i ∈ s, (‖x i‖^2 + energy (φ i) (x i)) ≤ ellipticity *
      ∑ i ∈ s, (‖curl N (φ i) (x i)‖^2 + ‖P N (φ i) (divergence N (φ i) (x i))‖^2 +
        ‖L N (φ i) (x i)‖^2) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => G1 hN (hf i hi) (x i)

end KS.Fiber
