import KSRefinement.FiberProjection

/-!
# A uniformly bounded right inverse of the coarse-link map

For the inf-sup estimate use just the principal alias. The active
frequency is bounded independently of the total number of aliases.
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ} (hN : 0 < N) {θ : Momentum} (hθ : ∀ i, |θ i| ≤ π)

def Lstar (N : ℕ) (θ : Momentum) : Vector →L[ℂ] Links N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => eu fun e => conj (link N (shifted θ e.1) e.2) * z e.2
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add]
    map_smul' := by intros; apply PiLp.ext; exact fun _ => mul_left_comm _ _ _ }

@[simp] theorem Lstar_apply (θ : Momentum) (z : Vector) (m : Alias N) (i : Dir) :
    Lstar N θ z (m,i) = conj (link N (shifted θ m) i) * z i := rfl

theorem link_adjoint (θ : Momentum) (x : Links N) (z : Vector) :
    ⟪L N θ x,z⟫_ℂ = ⟪x,Lstar N θ z⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,sum_comm (f := fun m i =>
    ⟪x (m,i),Lstar N θ z (m,i)⟫_ℂ)]
  apply sum_congr rfl
  intro i _
  simp only [L_apply,Lstar_apply,RCLike.inner_apply',map_sum,map_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def principal (hN : 0 < N) (θ : Momentum) (z : Vector) : Links N :=
  eu fun e => if e.1 = origin hN then z e.2 / link N θ e.2 else 0

theorem principal_low (z : Vector) : low hN (principal hN θ z) = principal hN θ z := by
  apply PiLp.ext
  rintro ⟨m,i⟩
  by_cases he : m = origin hN <;> simp [he,principal]

theorem principal_energy (z : Vector) :
    energy θ (principal hN θ z) = lap N θ * ‖principal hN θ z‖^2 := by
  rw [energy,links_sq,mul_sum]
  apply sum_congr rfl
  intro m _
  by_cases he : m = origin hN
  · rw [he,lambda,alias_origin]
  simp [principal,he]

include hN hθ

theorem principal_right (z : Vector) : L N θ (principal hN θ z) = z := by
  apply PiLp.ext
  intro i
  have hl : link N θ i ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by positivity) (link_lower hN hθ i))
  simpa [principal,mul_ite] using mul_div_cancel₀ (z i) hl

theorem principal_norm (z : Vector) : ‖principal hN θ z‖ ≤ 128 * ‖z‖ := by
  have hh := low_bound hN hθ (principal hN θ z)
  rwa [principal_low,principal_right hN hθ] at hh

theorem principal_bound (z : Vector) :
    energy θ (principal hN θ z) ≤ (128:ℝ)^4 * ‖z‖^2 := by
  have h : lap N θ ≤ 128^2 :=
    (lap_upper hN θ).trans (by
      rw [← frequency_sq]
      exact pow_le_pow_left₀ (sqrt_nonneg _) (frequency_bound hθ) _)
  rw [principal_energy]
  exact (mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) (principal_norm hN hθ z) 2)
    (sq_nonneg _) (by norm_num)).trans_eq (by ring)

theorem star_injective : Function.Injective (Lstar N θ) := by
  intro z w he
  have h : Lstar N θ (z-w) = 0 := by rw [map_sub,he,sub_self]
  have hx := link_adjoint θ (principal hN θ (z-w)) (z-w)
  rw [principal_right hN hθ,h,inner_zero_right] at hx
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hx)

end KS.Fiber
