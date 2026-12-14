import KSRefinement.RadialExpectation

/-!
# A finite Taylor expansion under expectation

An order k expansion of pure monomials controls any insertion with
2k bounded derivative rows. The bound is linear in its row budget.
-/
noncomputable section
namespace KS.Shell
open Finset
open scoped NNReal

variable {J : Type} [Fintype J] [DecidableEq J] {V : Family J} {B : ℕ → ℝ}
    {k n r : ℕ} {D C : ℝ} {F : Row J → ℝ}

structure Pure (V : Family J) (k : ℕ) (B : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ B n
  word : ∀ {n : ℕ} (w : Fin n → J), Approx k (B n) (expect V (entry w))

def radialCost (D : ℝ) (B : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => price D n
  | r+1, n => B n + radialCost D B r (n+1)

theorem radialCost_nonneg (hd : 0 ≤ D) (hb : ∀ j, 0 ≤ B j) (r n : ℕ) :
    0 ≤ radialCost D B r n := by
  induction r generalizing n with
  | zero => exact price_nonneg hd n
  | succ r ih => exact add_nonneg (hb n) (ih (n+1))

theorem Pure.radial (p : Pure V k B) (h : Admissible V D) (hf : Rows r F C)
    (w : Fin n → J) (m : ℕ) (hn : 2*k ≤ n+r) :
    Approx k (C * radialCost D B r n) (insertTest V w (Shell.radial m F)) := by
  induction r generalizing F C n m with
  | zero => exact h.radial_error w hf m hn
  | succ r ih =>
    obtain ⟨c,hc,hr⟩ := hf.2.2
    have h₁ := ((p.word w).scale (F 0)).weaken
      (mul_le_mul_of_nonneg_right (hf.bound 0) (p.nonneg n))
    have h₂ := Approx.sum (B := fun i => c i * radialCost D B r (n+1))
      (F := fun i => insertTest V (Fin.cons i w) (Shell.radial (m+1) (partialD i F)))
      univ (fun i _ => ih (hr i) (Fin.cons i w) (m+1) (by omega))
    have hb := radialCost_nonneg h.nonneg p.nonneg r (n+1)
    have h₃ := h₂.weaken (show _ ≤ C * radialCost D B r (n+1) by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hc hb)
    have h₄ := h₁.add h₃
    refine (((h₄.scale (divisor m)⁻¹).weaken
      (mul_le_of_le_one_left h₄.1 (divisor_le m))).weaken ?_).congr ?_
    · rw [radialCost,mul_add]
    · intro u _ t ht ht'
      exact (insert_radial (h.smooth t ht ht').1 hf w m u).symm

theorem Pure.insertion (p : Pure V k B) (h : Admissible V D) (hf : Rows (2*k) F C)
    (w : Fin n → J) :
    Approx k (C * radialCost D B (2*k) n) (insertTest V w F) :=
  p.radial h hf w 0 (by omega)

theorem Pure.test (p : Pure V k B) (h : Admissible V D) (hf : Rows (2*k) F C) :
    Approx k (C * radialCost D B (2*k) 0) (expect V F) := by
  have hv := p.insertion h hf (Fin.elim0 : Fin 0 → J)
  simpa [insertTest,entry] using hv

end KS.Shell
