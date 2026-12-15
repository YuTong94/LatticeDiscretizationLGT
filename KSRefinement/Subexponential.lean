import KSRefinement.AtBound

/-!
# Majorants for derivatives on cubic tori

A nonnegative majorant is allowed to grow with the period as long as
multiplication by any strictly decaying exponential makes it summable.
Finite sums and products preserve this property. In particular all
fixed powers of the volume are allowed.
-/
noncomputable section
namespace KS.Smooth
open Real
structure Subexponential (u : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  summable : ∀ r : ℝ, 0 < r → Summable fun i => u i * exp (-r*i)

namespace Subexponential
variable {u v : ℕ → ℝ} {a r : ℝ}

theorem const (ha : 0 ≤ a) : Subexponential (fun _ => a) := by
  refine ⟨fun _ => ha,fun r hr => ?_⟩
  simpa only [pow_zero,one_mul] using (summable_pow_mul_exp_neg_nat_mul 0 hr).mul_left a

theorem index : Subexponential (fun n => (n:ℝ)) :=
  ⟨fun _ => by positivity,fun _ hr => by simpa using summable_pow_mul_exp_neg_nat_mul 1 hr⟩

theorem mono (hv : Subexponential v) (hu : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ v i) :
    Subexponential u :=
  ⟨hu,fun r hr => Summable.of_nonneg_of_le (fun i => mul_nonneg (hu i) (exp_pos _).le)
    (fun i => mul_le_mul_of_nonneg_right (h i) (exp_pos _).le) (hv.summable r hr)⟩

theorem add (hu : Subexponential u) (hv : Subexponential v) :
    Subexponential (fun i => u i + v i) := by
  refine ⟨fun i => add_nonneg (hu.nonneg i) (hv.nonneg i),fun r hr => ?_⟩
  simp_rw [add_mul]
  exact (hu.summable r hr).add (hv.summable r hr)

theorem mul (hu : Subexponential u) (hv : Subexponential v) :
    Subexponential (fun i => u i * v i) := by
  refine ⟨fun i => mul_nonneg (hu.nonneg i) (hv.nonneg i),fun r hr => ?_⟩
  have hs := hu.summable _ (half_pos hr)
  refine Summable.of_nonneg_of_le (fun i =>
    mul_nonneg (mul_nonneg (hu.nonneg i) (hv.nonneg i)) (exp_pos _).le) ?_
    ((hv.summable _ (half_pos hr)).mul_left (∑' i, u i * exp (-(r/2)*i)))
  intro i
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (hs.le_tsum i (fun j _ => mul_nonneg (hu.nonneg j) (exp_pos _).le))
    (mul_nonneg (hv.nonneg i) (exp_pos _).le))
  rw [mul_mul_mul_comm (u i) (exp _) (v i),← exp_add]
  ring_nf

theorem pow (hu : Subexponential u) (k : ℕ) : Subexponential (fun i => (u i)^k) := by
  induction k with
  | zero => simpa using const zero_le_one
  | succ k ih => simpa only [pow_succ] using ih.mul hu

theorem max (hu : Subexponential u) (hv : Subexponential v) :
    Subexponential (fun i => max (u i) (v i)) :=
  (hu.add hv).mono (fun i => (hu.nonneg i).trans (le_max_left ..)) fun i =>
    max_le (le_add_of_nonneg_right (hv.nonneg i)) (le_add_of_nonneg_left (hu.nonneg i))

theorem shift (hu : Subexponential u) (j : ℕ) : Subexponential (fun i => u (i+j)) := by
  refine ⟨fun _ => hu.nonneg _,fun r hr => ?_⟩
  refine (((summable_nat_add_iff j).mpr (hu.summable r hr)).mul_right (exp (r*j))).congr ?_
  intro n
  rw [mul_assoc,← exp_add,Nat.cast_add]
  ring_nf

theorem compose (hu : Subexponential u) (hv : Subexponential v) (n : ℕ) :
    Subexponential (fun i => AtBound.compCost n (u i) (v i)) :=
  ((const (Nat.cast_nonneg n.factorial)).mul hu).mul (((const zero_le_one).max hv).pow n)

theorem absorb (hu : Subexponential u) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, u i * exp (-r*i) ≤ C * exp (-(r/2)*i) := by
  have hs := hu.summable _ (half_pos hr)
  have h (n : ℕ) : 0 ≤ u n * exp (-(r/2)*n) := mul_nonneg (hu.nonneg n) (exp_pos _).le
  refine ⟨_,tsum_nonneg h,fun i => le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (hs.le_tsum i (fun j _ => h j)) (exp_pos _).le)⟩
  rw [mul_assoc,← exp_add]
  ring_nf

end Subexponential
end KS.Smooth
