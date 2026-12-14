import KSRefinement.ElectricProduct

/-!
# Chain rule for integral powers of polynomial tests

The derivative pairing is the bilinear pairing without complex
conjugation. The formulas also hold when the test vanishes.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Energy Wilson

variable {N : ℕ} {d : ℕ} {f : Wave N}

theorem pow_mem (hf : f ∈ space N d) (n : ℕ) : f^n ∈ space N (n*d) := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem _
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact mul_mem ih hf

theorem pair_pow (e : Link N) (hf : f ∈ space N d) (n : ℕ) (U : Config N) :
    pair e f (f^(n+1)) U = (n+1:ℂ) * (f U)^n * pair e f f U := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),pair_mul e f (diff (pow_mem hf _)) (diff hf),Pi.add_apply,
      Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,ih,Nat.cast_succ]
    ring

theorem casimir_pow (e : Link N) (hf : f ∈ space N d) (n : ℕ) (U : Config N) :
    casimir e (f^(n+2)) U =
    (n+2:ℂ)*(f U)^n*(f U * casimir e f U - (n+1:ℂ)*pair e f f U) := by
  induction n with
  | zero =>
    rw [zero_add,sq,casimir_mul hf hf]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_zero]
    ring
  | succ n ih =>
    rw [show n+1+2 = n+2+1 from rfl,pow_succ _ (n+2),mul_comm (f^(n+2)),
      casimir_mul hf (pow_mem hf _)]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,ih,
      pair_pow e hf (n+1),Nat.cast_succ]
    ring

end KS.Hamiltonian.Poly
