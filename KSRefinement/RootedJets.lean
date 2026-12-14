import KSRefinement.TensorDifference
import KSRefinement.JetPair

/-!
# Supplying the diagonal terms to the two-cutoff recursion

For translation-covariant tensors use one weighted coefficient array at
each degree. The retained exponent is the same throughout the induction.
This specializes JetData and JetPair to the lifted diagonal of (15).
-/

noncomputable section
namespace KS.Rooted
open Real Iteration Finset

variable {ι Child L : Type} [Fintype Child] {r : L → ℕ} {μ s C : ℝ}

abbrev rate (s : ℝ) := s ^ (-(1/8:ℝ))
abbrev Space (L : Type) (d : Degree 5) : Type := Coeff L d.k

namespace Hierarchy
variable (H : Hierarchy (ι × Bool) Child L r μ s C)

/-- A one-step comparison of the linearized tree coordinates. -/
def Compared : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ a m c,
    LiftBound r μ (s^(0+1:ℕ)) (M * (rate s)^m)
      (H.lift (a,false) m 0 (fun _ => c) - H.lift (a,true) m 0 (fun _ => c))

theorem comparison (h : H.Compared) {J : ℕ} (d : Degree J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a m (v : Coeff L d.k),
      ‖H.D d (a,false) m v - H.D d (a,true) m v‖ ≤ K * (rate s)^m * ‖v‖ := by
  obtain ⟨M,hM,hD⟩ := h
  have hs := zero_lt_two.trans_le H.grouping
  have hc := H.constant
  have hp := prefactor_nonneg H.decay d.k
  let A := (d.k:ℝ) * (prefactor H.decay d.k * (M * C^(d.k-1)) * (s^(-2:ℝ))^d.k)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨s^((1:ℝ)-d.ell) * (Fintype.card Child : ℝ) * A,by positivity,fun a m v => ?_⟩
  have hk := lt_of_lt_of_le zero_lt_two d.minDeg
  rw [D_apply,D_apply,← smul_sub,← sum_sub_distrib,norm_smul,
    Real.norm_of_nonneg (rpow_nonneg hs.le _)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (rpow_nonneg hs.le _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => A * (rate s)^m * ‖v‖) ?_)
    (rpow_nonneg hs.le _)).trans ?_
  · intro c _
    refine (LiftBound.difference (H.estimate (a,false) m 0 (fun _ => c))
      (H.estimate (a,true) m 0 (fun _ => c)) (hD a m c) hk v).trans_eq ?_
    unfold A
    simp only [pow_one]
    ring_nf
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Hierarchy

/-- The analytic hypotheses remaining after the product and diagonal
difference estimates. The only initial data for the non-Gaussian
coefficients are at depth zero. -/
structure Recursion (H : Hierarchy (ι × Bool) Child L r μ s C) where
  x : ∀ d, ι × Bool → ℕ → Space L d
  source : ∀ d, ι × Bool → ℕ → EarlierJet (Space L) d → Space L d
  gaussian : ∀ d, d.Gaussian → UniformRate 1 (x d)
  initial : ∀ d, ¬d.Gaussian → ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖x d i 0‖ ≤ A
  step : ∀ d, ¬d.Gaussian → ∀ i m,
    x d i (m+1) = H.D d i m (x d i m) + source d i m (fun e => x e.val i m)
  envelope : ∀ d, ¬d.Gaussian → ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧
    ∀ i n (z : EarlierJet (Space L) d) (R : ℝ), 0 ≤ R → (∀ e, ‖z e‖ ≤ R) →
      ‖source d i n z‖ ≤ A * (1+R)^k
  gauss : ∀ d, d.Gaussian → UniformRate (rate s)
    (fun i n => x d (i,false) n - x d (i,true) n)
  lipschitz : ∀ d, ¬d.Gaussian → ∀ R : ℝ, 0 < R →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i n (z w : EarlierJet (Space L) d) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖z e‖ ≤ R) → (∀ e, ‖w e‖ ≤ R) → (∀ e, ‖z e - w e‖ ≤ δ) →
      ‖source d (i,false) n z - source d (i,true) n w‖ ≤ K * (δ + (rate s)^n)

namespace Recursion
variable {H : Hierarchy (ι × Bool) Child L r μ s C} (R : Recursion H)

def jets : JetData (ι × Bool) where
  E := Space L
  s := s
  hs := one_lt_two.trans_le H.grouping
  x := R.x
  D := H.D
  source := R.source
  gaussian := R.gaussian
  products := fun d _ => H.products d
  initial := R.initial
  step := R.step
  envelope := R.envelope

theorem pair (h : H.Compared) : JetPair R.jets :=
  ⟨R.gauss,fun d _ => H.comparison h d,R.lipschitz⟩

theorem uniform (h : H.Compared) :
    ∃ A : ℝ, 0 < A ∧ ∀ d i n,
      ‖R.x d (i,false) n - R.x d (i,true) n‖ ≤ A * (rate s)^n :=
  (R.pair h).uniform

end Recursion
end KS.Rooted
