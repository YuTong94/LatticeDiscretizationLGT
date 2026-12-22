import KSRefinement.ShellRecursion

/-!
# Uniform expansion of the shell moments and perturbation energy

The numerical recursion is independent of the coordinate set. The
dependence on its cardinality first appears when the extensive energy
is used as the test function.
-/
noncomputable section
namespace KS.Shell
open Finset MeasureTheory
open scoped NNReal

variable {J : Type} [Fintype J] [DecidableEq J] {v : ℕ → Row J → ℝ}
  {L r k n : ℕ} {C D : ℝ}

def momentCost (L : ℕ) (D : ℝ) : ℕ → ℕ → ℝ
  | 0 => price (L*D)
  | k+1 => nextCost L D k (momentCost L D k)

def testCost (L : ℕ) (D : ℝ) (k n : ℕ) :=
  radialCost (L*D) (momentCost L D k) (2*k) n

def energyCost (L : ℕ) (D : ℝ) (k : ℕ) := powerCost L * testCost L D k 0

theorem Perturbation.pure (h : Perturbation v L r C D) (hk : 2*k ≤ r+2) :
    Pure (potential v L) k (momentCost L D k) := by
  induction k with
  | zero =>
    exact ⟨price_nonneg h.admissible.nonneg,fun w => h.admissible.entry_error w (by omega)⟩
  | succ k ih =>
    exact h.step (by omega) (ih (by omega))

theorem Perturbation.insertion (h : Perturbation v L r C D) (hk : 2*k ≤ r+2)
    {F : Row J → ℝ} {A : ℝ} (hf : Rows (2*k) F A) (w : Fin n → J) :
    Approx k (A * testCost L D k n) (insertTest (potential v L) w F) :=
  (h.pure hk).insertion h.admissible hf w

theorem Perturbation.energy (h : Perturbation v L r C D) (hk : 2*k ≤ r+1) :
    Approx k ((C + Fintype.card J * D) * energyCost L D k)
      (fun u t => expect (potential v L) (potential v L t) u t) := by
  have a := (h.pure (k := k) (by omega)).polynomial (v := v)
    h.admissible (Fin.elim0 : Fin 0 → J) (fun j hj => (h.terms j hj).lower hk)
  rw [energyCost,mul_left_comm]
  simpa only [insertTest,entry,Fintype.prod_empty,one_mul] using! a

end KS.Shell
