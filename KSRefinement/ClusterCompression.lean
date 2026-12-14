import KSRefinement.CoefficientSeries
import KSRefinement.ClusterOutput

/-!
# Compression of interacting input tensors

Only a polynomial price is assigned to the derivatives of each term.
The output diameter is measured in new cells, including all path
locations. A single coefficient norm controls the entire series at
every fixed order at twice the working exponent.
-/

noncomputable section
namespace KS.Cluster
open Rooted Real

variable {X Y I : Type} [Fintype I] {D : Distance X} {μ A s R : ℝ}
  {f : Array X I} {r : Y → ℕ}

theorem Bound.localized (hf : Bound D 0 f A) (hm : 0 ≤ μ)
    (hr : ∀ x, f x ≠ 0 → (D.diam x : ℝ) ≤ R) :
    Bound D μ f (exp (μ*R) * A) := by
  refine ⟨mul_nonneg (exp_pos _).le hf.nonneg,fun i a =>
    ((hf.mass i a).scale (exp_pos (μ*R)).le).smaller (D.pin_nonneg _ _ _ _) fun x => ?_⟩
  by_cases hx : f x = 0
  · simp [Distance.pin,hx]
  simp only [Distance.pin,Distance.w,zero_mul,exp_zero,one_mul]
  split
  · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr x hx) hm))
      (abs_nonneg _)
  rw [mul_zero]

structure Compressed (D : Distance X) (I : Type) [Fintype I] (r : Y → ℕ) (s : ℝ) where
  term : Y → Array X I
  power : ℕ
  cost : ℝ
  margin : ℝ
  nonneg : 0 ≤ cost
  charges : ∀ y, Bound D 0 (term y) (cost * (1+(r y:ℝ))^power)
  inside : ∀ y x, term y x ≠ 0 → (D.diam x : ℝ) ≤ 2*(r y:ℝ)/s + margin

namespace Compressed
variable (C : Compressed D I r s) (hm : 0 < μ) (hs : 4 < s)

include hm hs in
theorem reserve :
    ∃ A : ℝ, 0 < A ∧ ∀ y,
      (1 + (r y:ℝ))^C.power * exp (2*μ*(2*(r y:ℝ)/s + C.margin)) ≤ A * weight μ r y := by
  obtain ⟨A,ha,h⟩ := Compression.reserve C.power hm hs C.margin
  exact ⟨A,ha,fun _ => h _ (Nat.cast_nonneg _)⟩

variable [Nonempty I]

def series : Series Y (Kernel D (2*μ) I) where
  term y := (weight μ r y)⁻¹ • Kernel.mk _
    ((C.charges y).localized (by positivity : 0 ≤ 2*μ) (C.inside y))
  cost := C.cost * (C.reserve hm hs).choose
  nonneg := mul_nonneg C.nonneg (C.reserve hm hs).choose_spec.1.le
  bound := by
    intro y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (weight_pos _ _ _)),
      inv_mul_le_iff₀ (weight_pos _ _ _)]
    have hh := (C.charges y).localized (by positivity : 0 ≤ 2*μ) (C.inside y)
    refine (Kernel.norm_le (f := Kernel.mk _ hh) hh).trans ?_
    have he := mul_le_mul_of_nonneg_left ((C.reserve hm hs).choose_spec.2 y) C.nonneg
    exact (le_of_eq (by ring : exp (2*μ*(2*(r y:ℝ)/s + C.margin)) *
      (C.cost * (1+(r y:ℝ))^C.power) = C.cost * ((1+(r y:ℝ))^C.power *
        exp (2*μ*(2*(r y:ℝ)/s + C.margin))))).trans (he.trans_eq (by ring))

def apply : Array₁ Y →L[ℝ] Kernel D (2*μ) I := (C.series hm hs).op

theorem expanded (v : Array₁ Y) (x : I → X) :
    HasSum (fun y => v y * (weight μ r y)⁻¹ * C.term y x) ((C.apply hm hs v).val x) := by
  have h := (Kernel.eval D (by positivity : 0 ≤ 2*μ) x).hasSum ((C.series hm hs).hasSum v)
  refine h.congr_fun fun y => ?_
  change _ = v y * ((weight μ r y)⁻¹ * C.term y x)
  rw [mul_assoc]

theorem local_rule {S : Block.Schedule} {d : Iteration.Degree 5}
    {v : Block.Rule d (Array₁ Y)} (hv : Block.Local S v) :
    Block.Local S (d := d) (fun j z => C.apply hm hs (v j z)) :=
  hv.map (C.apply hm hs)

end Compressed
end KS.Cluster
