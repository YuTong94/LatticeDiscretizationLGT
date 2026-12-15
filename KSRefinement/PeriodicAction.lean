import KSRefinement.GridExpansion
import KSRefinement.FiberMinimum

/-!
# Energy and minimization in the periodic fibers

The power is measured on the microscopic lattice. The factor in front
of the sum of mode actions is exactly the number of microscopic sites.
-/
noncomputable section
namespace KS.Modes
open Cover (Site Edge Field)
open Fiber (Dir Alias Links Vector)
open Grid (Point site)
open Block (scaledCurl)
open SlabTime (Short micro total spectralEnergy weightedWave)
open Finset
open scoped Classical

variable {N T M : ℕ} [NeZero N] [NeZero T] {c : ℝ} {B : Field}
  {X Y : Frequency N T → Links M}

def weight (c : ℝ) (p : Index N T M) :=
  Slab.magnetic c (Slab.spatial (theta p.1) p.2) (Slab.temporal (theta p.1) p.2)

def modeAction (c : ℝ) (X : Frequency N T → Links M) (p : Index N T M) :=
  Slab.action c (theta p.1) p.2 (X p.1)

def action (c : ℝ) (X : Frequency N T → Links M) := ∑ p, modeAction c X p

omit [NeZero N] [NeZero T] in
theorem mode_formula (hc : 0 < c) (X : Frequency N T → Links M) (p : Index N T M) :
    2*c * modeAction c X p = ‖cycle X 0 1 p‖^2 + ‖cycle X 0 2 p‖^2 +
      c * (weight c p * ‖cycle X 1 2 p‖^2) := by
  rw [modeAction,mul_comm (2:ℝ),mul_assoc,Slab.action_eq _ hc]
  unfold weight cycle
  field_simp
  ring

theorem action_value (hc : 0 < c) (X : Frequency N T → Links M) :
    2 * (M:ℝ)^2 * action c X =
      ∑ χ, Fiber.value (Slab.hessian M c (theta χ)) (X χ) := by
  rw [action,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun χ _ => (Slab.hessian_action (theta χ) hc (X χ)).symm

variable [NeZero M]

theorem Expansion.electric (h : Expansion X B) (i j : Dir) :
    total (N*M) (T*M) (fun x => scaledCurl 1 B i j x ^ 2) =
      (Fintype.card (Point (N*M) (T*M)) : ℝ) * ∑ p, ‖cycle X i j p‖^2 :=
  parseval_square waves_injective (f := fun z => scaledCurl 1 B i j (site z)) (h.curl_synth i j)

theorem Expansion.magnetic (h : Expansion X B) (c : ℝ) :
    total (N*M) (T*M) (fun x =>
      (∑ p, weightedWave c (theta p.1) p.2 (cycle X 1 2 p) x) * scaledCurl 1 B 1 2 x) =
      (Fintype.card (Point (N*M) (T*M)) : ℝ) * ∑ p, weight c p * ‖cycle X 1 2 p‖^2 :=
  parseval_weight waves_injective (f := fun z => scaledCurl 1 B 1 2 (site z))
    (h.curl_synth 1 2) (weight c)

theorem Expansion.micro_action (hc : Short c) (h : Expansion X B)
    (hb : Flat.Periodic (N*M) (T*M) B) :
    micro (N*M) (T*M) c B = (Fintype.card (Point (N*M) (T*M)) : ℝ) * action c X := by
  apply mul_left_cancel₀ (mul_pos zero_lt_two hc.1).ne'
  have he := h.electric 0 1
  have hf := h.electric 0 2
  have hg := h.magnetic c
  rw [SlabTime.micro_spectral hc hb (fun p : Index N T M => theta p.1) Prod.snd
    (cycle X 1 2) (fun _ => recurrent _) (h.curl_real 1 2)]
  unfold total at he hf hg ⊢
  simp only [spectralEnergy,sum_add_distrib,← mul_sum,he,hf,hg]
  rw [mul_left_comm (2*c),action,mul_sum (a := 2*c)]
  simp only [mode_formula hc.1,sum_add_distrib,← mul_sum]
  ring

theorem action_minimum (hc : 0 < c) {v : Frequency N T → Vector}
    (hx : ∀ χ, X χ = Slab.lift hc (NeZero.pos M) (zone χ) (v χ))
    (hy : ∀ χ, Fiber.L M (theta χ) (Y χ) = v χ) : action c X ≤ action c Y := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (M:ℝ)^2)
  rw [action_value hc,action_value hc]
  apply sum_le_sum
  intro χ _
  rw [hx χ]
  exact (Slab.quadratic M hc (theta χ)).minimal (NeZero.pos M) (zone χ) (hy χ)

end KS.Modes
