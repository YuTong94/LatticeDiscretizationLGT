import KSRefinement.Subexponential
import KSRefinement.InteriorJet

/-!
# Exponentially small derivatives from value comparisons

Normalize the differences by their varying derivative majorant.
Interior interpolation now uses fixed constants. Multiplying back
preserves exponential decay at a smaller rate.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Decay Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {u : ℕ → ℝ} {R r : ℝ} {f : ℕ → E → ℝ} {g : E → ℝ}

theorem interpolated_sequence (n : ℕ) (a : KernelCost) (hr : r < R)
    (hu : Subexponential u) :
    ∃ b : KernelCost, ∀ i : ℕ, ∀ g : E → ℝ,
      (∀ x, ‖x‖ < R → AtBound (n+1) g x (u i)) →
      (∀ x, ‖x‖ < R → ‖g x‖ ≤ a.size*exp (-a.rate*i)) →
      ∀ x, ‖x‖ < r → AtBound n g x (b.size*exp (-b.rate*i)) := by
  obtain ⟨c,hc⟩ := interior_jet n hr a zero_le_one
  let v := fun i => 1+u i
  have hv : Subexponential v := (Subexponential.const zero_le_one).add hu
  obtain ⟨D,hd,h⟩ := hv.absorb c.pos
  refine ⟨⟨c.rate/2,c.size*D,half_pos c.pos,mul_nonneg c.nonneg hd⟩,?_⟩
  intro i g hf he x hx
  have h₁ : 1 ≤ v i := le_add_of_nonneg_right (hu.nonneg i)
  have hp : 0 < v i := zero_lt_one.trans_le h₁
  let G (x : E) := (v i)⁻¹ • g x
  have hh : AtBound n G x (c.size*exp (-c.rate*i)) := by
    have hw (b : KernelCost) : b.weight (i:ℝ) 0 = b.size*exp (-b.rate*i) := by
      rw [KernelCost.weight,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    rw [← hw]
    refine hc E ℝ G (i:ℝ) 0 ?_ ?_ x hx
    · intro y hy
      apply ((hf y hy).smul (v i)⁻¹).mono
      rw [abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
      exact le_add_of_nonneg_left zero_le_one
    intro y hy
    unfold G
    rw [hw,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h₁)).trans (he _ hy)
  have h₀ := hh.smul (v i)
  have hG : (fun y => v i • G y) = g := by
    funext y
    exact smul_inv_smul₀ hp.ne' _
  rw [hG,abs_of_pos hp] at h₀
  apply h₀.mono
  change v i * (c.size * exp (-c.rate*i)) ≤ c.size*D*exp (-(c.rate/2)*i)
  rw [mul_left_comm,mul_assoc c.size D]
  exact mul_le_mul_of_nonneg_left (h i) c.nonneg

theorem incremental_bounds (n : ℕ) (a : KernelCost) (hr : r < R)
    (hu : Subexponential u) :
    ∃ b : KernelCost, ∀ f : ℕ → E → ℝ,
      (∀ i x, ‖x‖ < R → AtBound (n+1) (f i) x (u i)) →
      (∀ i x, ‖x‖ < R → ‖f (i+1) x - f i x‖ ≤ a.size*exp (-a.rate*i)) →
      ∀ i x, ‖x‖ < r →
        AtBound n (fun y => f (i+1) y - f i y) x (b.size*exp (-b.rate*i)) := by
  obtain ⟨b,h⟩ := interpolated_sequence (E := E) n a hr ((hu.shift 1).add hu)
  exact ⟨b,fun f hf he i => h i _ (fun x hx => (hf (i+1) x hx).sub (hf i x hx)) (he i)⟩

end KS.Smooth
