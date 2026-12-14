import KSRefinement.BinaryBlock
import KSRefinement.BlockNesting

/-!
# Identifying the 27 quaternion weights with the tensor of differences

The two independent binary offsets in the Gaussian block operator
give exactly the product tent after taking their difference.
-/
noncomputable section
namespace KS.Binary
open Cover Finset Fiber
open Block (Offset tent weight)

abbrev DigitPair := Fin 2 × Fin 2

def difference (p : DigitPair) : ℤ := (p.1.val : ℤ) - p.2.val

theorem difference_sum (f : ℤ → ℝ) :
    ∑ p : DigitPair, f (difference p) = 4 * ∑ i, tent i * f (delta i) := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two,Fin.sum_univ_three,difference,delta,tent,show (2 : Fin 3) ≠ 1 by decide]
  ring

def bits : DigitPair × DigitPair × DigitPair ≃ Alias 2 × Alias 2 where
  toFun p := (![p.1.1,p.2.1.1,p.2.2.1],![p.1.2,p.2.1.2,p.2.2.2])
  invFun p := ((p.1 0,p.2 0),(p.1 1,p.2 1),(p.1 2,p.2 2))
  left_inv _ := rfl
  right_inv p := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem bits_offset (p : DigitPair × DigitPair × DigitPair) :
    anchor (bits p).1 + -anchor (bits p).2 =
      point (difference p.1) (difference p.2.1) (difference p.2.2) := by
  funext i
  fin_cases i <;> rfl

theorem tent_weights (f : Site → ℝ) :
    ∑ u : Alias 2, ∑ w : Alias 2, f (anchor u + -anchor w) =
      64 * ∑ b : Offset, weight b * f (offset b) := by
  rw [← Fintype.sum_prod_type (fun p : Alias 2 × Alias 2 => f (anchor p.1 + -anchor p.2)),
    ← bits.sum_comp]
  simp only [bits_offset]
  have prod (X Y : Type) [Fintype X] [Fintype Y] (g : X × Y → ℝ) :
      ∑ xy, g xy = ∑ x, ∑ y, g (x,y) := Fintype.sum_prod_type g
  simp only [prod DigitPair (DigitPair × DigitPair),prod DigitPair DigitPair,
    prod (Fin 3) (Fin 3 × Fin 3),prod (Fin 3) (Fin 3)]
  have h₁ (a b : ℤ) := difference_sum (fun c => f (point a b c))
  have h₂ (a : ℤ) := difference_sum (fun b => 4 * ∑ k, tent k * f (point a b (delta k)))
  have h₃ := difference_sum (fun a => 4 * ∑ j, tent j *
    (4 * ∑ k, tent k * f (point a (delta j) (delta k))))
  simp_rw [h₁,h₂,h₃]
  simp only [mul_sum,weight,offset]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

end KS.Binary
