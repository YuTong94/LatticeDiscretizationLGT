import KSRefinement.SquareChart
import KSRefinement.MorseWindow

/-!
# Solution and regularity of the inverse Morse substitution
-/
noncomputable section
namespace KS.Flat
open Decay Metric Filter Topology Real
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {x v y z : I → ℝ} {f : (I → ℝ) → ℝ} {a η U D ρ G W V r : ℝ}

def inverseMorse (f : (I → ℝ) → ℝ) (x : I → ℝ) (r : ℝ) :=
  squareInverse (morseRoot f x 0) (morseRoot f x 0)⁻¹ (morseMap f x) r

variable [PseudoMetricSpace I]
namespace MorseData
variable (h : MorseData f x a η U D ρ G W V)
  (hw : MorseWindow a D (morseCost G W V) r)
include h hw

theorem lower (hv : ‖v‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖v-z‖ ≤ 2*D*‖morseMap f x v - morseMap f x z‖ := by
  have hi := h.root_inverse (z := 0) (by simpa using h.radius.le)
  rw [mul_assoc]
  exact ((h.level hw).square_lower hv hz).trans (mul_le_mul_of_nonneg_left
    (hi.sup_bound h.control.rate.le h.control.invSize.le _) zero_le_two)

theorem undo (hv : ‖v‖ ≤ r) : inverseMorse f x r (morseMap f x v) = v :=
  (h.level hw).square_undo hv

theorem injective : Set.InjOn (morseMap f x) (closedBall 0 r) := by
  intro v hv z hz he
  rw [← h.undo hw (mem_closedBall_zero_iff.mp hv),he,h.undo hw (mem_closedBall_zero_iff.mp hz)]

theorem solve (hy : ‖y‖ < morseImage r D) :
    let z := inverseMorse f x r y
    ‖z‖ < r ∧ morseMap f x z = y ∧
      (∀ w, ‖w‖ ≤ r → morseMap f x w = y → w = z) ∧
      Tendsto (fun n : ℕ => (frozenIteration (morseRoot f x 0)⁻¹ (morseMap f x) y)^[n] 0)
        atTop (𝓝 z) := by
  apply (h.level hw).square_solve
  rw [morseMap_zero,sub_zero]
  have hi := h.root_inverse (z := 0) (by simpa using h.radius.le)
  exact (hi.sup_bound h.control.rate.le h.control.invSize.le _).trans_lt
    (morse_margin h.control.invSize hy)

theorem covers : ball (0:I → ℝ) (morseImage r D) ⊆ morseMap f x '' ball 0 r := by
  intro y hy
  obtain ⟨hz,he,_⟩ := h.solve hw (mem_ball_zero_iff.mp hy)
  exact ⟨_,mem_ball_zero_iff.mpr hz,he⟩

theorem inverse_size (hy : ‖y‖ < morseImage r D) :
    ‖inverseMorse f x r y‖ ≤ 2*D*‖y‖ := by
  obtain ⟨hz,he,_⟩ := h.solve hw hy
  have hh := h.lower hw hz.le (z := 0) (by simpa using hw.positive.le)
  rwa [he,morseMap_zero,sub_zero,sub_zero] at hh

theorem inverse_derivative (hv : ‖v‖ < r) :
    HasFDerivAt (inverseMorse f x r)
      (Matrix.toLin' (jacobian (morseMap f x) v)⁻¹).toContinuousLinearMap (morseMap f x v) ∧
    ∀ n : ℕ, ContDiffAt ℝ n (inverseMorse f x r) (morseMap f x v) :=
  (h.level hw).square_smooth_inverse hv

theorem inverse_rows (hv : ‖v‖ ≤ r) :
    let J := jacobian (morseMap f x) v
    J*J⁻¹ = 1 ∧ J⁻¹*J = 1 ∧ Rows ρ (2*D) J⁻¹ ∧ Rows ρ (2*D) (J⁻¹)ᵀ := by
  obtain ⟨ha,hb,he⟩ := (h.level hw).square_inverse hv
  obtain ⟨_,_,hc,ht⟩ := (h.level hw).inverse hv
  have hz : ‖(0:I → ℝ)‖ ≤ a := by simpa using h.radius.le
  have hi := h.root_inverse hz
  have hd := h.control.invSize.le
  have hr := h.control.rate.le
  refine ⟨ha,hb,?_⟩
  rw [he,Matrix.transpose_mul,transpose_posDef (h.roots 0 hz).pos.inv]
  have hr₁ : Rows ρ 2 (1+liftMatrix (morseRoot f x 0) (morseRoot f x 0)⁻¹
      (morseMap f x) v)⁻¹ := hc
  have hr₂ : Rows ρ 2 ((1+liftMatrix (morseRoot f x 0) (morseRoot f x 0)⁻¹
      (morseMap f x) v)⁻¹)ᵀ := ht
  exact ⟨hr₁.product hi hr zero_le_two hd,by
    rw [mul_comm 2 D]; exact hi.product hr₂ hr hd zero_le_two⟩

theorem inverse_on_ball (hy : ‖y‖ < morseImage r D) :
    let z := inverseMorse f x r y
    HasFDerivAt (inverseMorse f x r)
      (Matrix.toLin' (jacobian (morseMap f x) z)⁻¹).toContinuousLinearMap y ∧
    (∀ n : ℕ, ContDiffAt ℝ n (inverseMorse f x r) y) ∧
    f (x+z) - f x = mass y / 2 := by
  obtain ⟨hz,he,_⟩ := h.solve hw hy
  have hi := h.inverse_derivative hw hz
  have hen := h.energy _ (hz.le.trans hw.inside.le)
  rw [he] at hi hen
  exact ⟨hi.1,hi.2,hen⟩

end MorseData
end KS.Flat
