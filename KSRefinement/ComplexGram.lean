import KSRefinement.ComplexTent
import KSRefinement.FiberProjection

/-!
# Inverting the vertex Gram scalar uniformly
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Metric Real

variable {N : ℕ} {θ : Momentum} {z : Point}

def gram (N : ℕ) (z : Point) := ∑ m : Alias N, vertex z m ^ 2
def gramCost := tentCost ^ 2 * aliasCost ^ 3
def gramRadius := Disk.shrink 1 gramCost ((1/2)^12/2)
def inverseCost : ℝ := ((1/2)^12/2)⁻¹

theorem gramCost_pos : 0 < gramCost := mul_pos (pow_pos tentCost_pos _) (pow_pos aliasCost_pos _)
theorem inverseCost_pos : 0 < inverseCost := by unfold inverseCost; positivity
theorem gramRadius_pos : 0 < gramRadius :=
  Disk.positive zero_lt_one gramCost_pos (by norm_num)

theorem gram_holo (N : ℕ) : Differentiable ℂ (gram N) :=
  Differentiable.fun_sum fun m _ => (vertex_holo m).pow 2

@[simp] theorem gram_real (N : ℕ) (θ : Momentum) :
    gram N (center θ) = (Fiber.gram N θ:ℂ) := by
  simp only [gram,Fiber.gram,vertex_real,Complex.ofReal_sum,Complex.ofReal_pow]

theorem gram_bound (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) 1) :
    ‖gram N z‖ ≤ gramCost := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_decay hN hθ) (sq_nonneg tentCost))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (vertex_bound hN h m) 2).trans ?_
  rw [mul_pow,sq (decay _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (decay_pos _ _).le (decay_le _ _))
    (sq_nonneg _)

theorem gram_lower (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) gramRadius) :
    (1/2)^12/2 ≤ ‖gram N z‖ := by
  refine Disk.away (f := gram N) (x := center θ) zero_lt_one gramCost_pos (by norm_num)
    (fun u _ => gram_holo N u) (fun _ hu => gram_bound hN hθ hu) ?_ h
  rw [gram_real,Complex.norm_real,Real.norm_of_nonneg (Fiber.gram_pos hN hθ).le]
  exact (pow_le_pow_left₀ (by norm_num) half_chord 12).trans (Tent.vertex_gram hN hθ).1

theorem gram_ne (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) gramRadius) :
    gram N z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (gram_lower hN hθ h))

theorem inverse_bound (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) gramRadius) :
    ‖(gram N z)⁻¹‖ ≤ inverseCost := by
  rw [norm_inv]
  exact (inv_le_inv₀ (norm_pos_iff.mpr (gram_ne hN hθ h)) (by norm_num)).mpr (gram_lower hN hθ h)

end KS.Strip
