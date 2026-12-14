import KSRefinement.DecayBasic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Exponential conjugation without a volume factor

Compare the quadratic form of H to the real quadratic form of D H D⁻¹
with D(i,i) = exp(θ d(i,z)). The conjugated matrix need not be symmetric.
Its loss of coercivity is at most q C for θ = q μ. The proof uses a
symmetric majorant for the absolute entries of the difference.
-/
noncomputable section
namespace KS.Decay
open Real Finset

private theorem exp_segment {q a : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    exp (q * a) ≤ 1 + q * exp a := by
  have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ 0)
    hq (sub_nonneg.mpr hq') (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  linarith

theorem exp_distortion {q a t : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h₁ : t ≤ q * a) (h₂ : -t ≤ q * a) :
    |1 - exp t| ≤ q * exp a := by
  have hu := (exp_le_exp.mpr h₁).trans (exp_segment hq hq')
  have hl := (exp_le_exp.mpr h₂).trans (exp_segment hq hq')
  exact abs_le.mpr ⟨by linarith, by linarith [add_one_le_exp t, add_one_le_exp (-t)]⟩

variable {X : Type} [Fintype X] {g μ C q : ℝ} {H : Matrix X X ℝ}

/-- A form comparison by an absolute symmetric Schur majorant. -/
theorem compare_forms {A B : Matrix X X ℝ} (K : X → X → ℝ)
    (hK : ∀ i j, K i j = K j i)
    (hdom : ∀ i j, |A i j - B i j| ≤ K i j) (hrow : ∀ i, ∑ j, K i j ≤ C)
    (v : X → ℝ) : quad A v - quad B v ≤ C * mass v := by
  let t : X → X → ℝ := fun i j => K i j * (v i)^2
  have h₁ (i j : X) :
      v i * A i j * v j - v i * B i j * v j ≤ (t i j + t j i) / 2 := by
    have hpos := (abs_nonneg _).trans (hdom i j)
    have hu : |v i| * |v j| ≤ ((v i)^2 + (v j)^2)/2 := by
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    rw [show v i * A i j * v j - v i * B i j * v j =
      (A i j - B i j) * (v i * v j) by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    apply (mul_le_mul (hdom i j) hu (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hpos).trans
    unfold t
    rw [hK j i]
    exact le_of_eq (by ring)
  have h₂ : ∑ i, ∑ j, t i j ≤ C * mass v := by
    unfold t mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  unfold quad
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, (t i j + t j i) / 2 := by
      apply sum_le_sum
      intro i _
      rw [← sum_sub_distrib]
      exact sum_le_sum fun j _ => h₁ i j
    _ = ∑ i, ∑ j, t i j := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      have hs : ∑ i, ∑ j, t j i = ∑ i, ∑ j, t i j := Finset.sum_comm
      rw [hs]
      ring
    _ ≤ _ := h₂

variable [PseudoMetricSpace X]

def twist (H : Matrix X X ℝ) (θ : ℝ) (z : X) : Matrix X X ℝ :=
  Matrix.of fun i j => H i j * exp (θ * dist i z - θ * dist j z)

/-- The admissible fraction of the input exponent is independent of X. -/
theorem Gap.twisted (gap : Gap g H) (symm : ∀ i j, H i j = H j i)
    (rows : Rows μ C H) (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hq' : q ≤ 1) (z : X) :
    Gap (g - q*C) (twist H (q*μ) z) := by
  let K (i j : X) := q * (exp (μ * dist i j) * |H i j|)
  have hs (i j : X) : K i j = K j i := by unfold K; rw [symm i j, dist_comm i j]
  have hr (i : X) : ∑ j, K i j ≤ q*C := by
    unfold K
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (rows i) hq
  have hd (i j : X) : |H i j - twist H (q*μ) z i j| ≤ K i j := by
    have h := mul_nonneg hq hμ
    have h₁ := mul_le_mul_of_nonneg_left (dist_triangle i j z) h
    have h₂ := mul_le_mul_of_nonneg_left (dist_triangle j i z) h
    rw [dist_comm j i] at h₂
    have he : |1 - exp (q*μ * dist i z - q*μ * dist j z)| ≤ q*exp (μ*dist i j) :=
      exp_distortion hq hq' (by linarith) (by linarith)
    unfold K
    rw [twist, Matrix.of_apply]
    rw [show H i j - H i j * exp (q*μ * dist i z - q*μ * dist j z) =
      (1 - exp (q*μ * dist i z - q*μ * dist j z)) * H i j by ring, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
  intro v
  have hh := compare_forms K hs hd hr v
  linarith [gap v]

omit [Fintype X] in
/-- Shifting by a real scalar affects only the diagonal. -/
theorem twist_shift [DecidableEq X] (H : Matrix X X ℝ) (u θ : ℝ) (z : X) :
    twist (shift H u) θ z = shift (twist H θ z) u := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [shift, twist]
  · simp [shift, twist, Matrix.one_apply, h]

end KS.Decay
