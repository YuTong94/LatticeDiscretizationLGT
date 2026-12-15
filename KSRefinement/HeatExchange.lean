import KSRefinement.BondTransfer

/-!
# One-link comparison for the exact interacting kernel

At each step of a symmetric splitting, exchange the same link with
a free copy. The kinetic factors cancel, and the losses from the
magnetic insertion add up to the physical time times a single-bond
bound. The constant is independent of the number of links.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}
namespace Family
variable (B : Family N hG a) (P : Family N hG 0)

open Bond

theorem free_swap (ht : 0 < t) (e : Link N) (U V W X : Config N) :
    P.k t U V * P.k t W X =
      P.k t (take e U W) (take e V X) * P.k t (take e W U) (take e X V) := by
  let Q := (family 1 hG 0).some
  simp only [Q.free_product P ht,← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  simp only [take]
  split <;> first | rfl | exact mul_comm _ _

theorem step_exchange (ht : 0 < t) (a : ℝ) (e : Link N) :
    Bound e (P.electricStep a t) (P.k t) (t*(16/(G*a^2))) := by
  refine ⟨P.step_continuous _ _,P.continuous_k _,fun U V => (P.step_le a ht U V).1,
    P.nonnegative ht,fun U V W X => ?_⟩
  rw [electricStep,electricStep,mul_assoc,mul_assoc (damp _ _ _ _),P.free_swap ht e,← mul_assoc (exp _)]
  exact mul_le_mul_of_nonneg_right (damp_take e hG ht.le a U W)
    (mul_nonneg (P.nonnegative ht _ _) (P.nonnegative ht _ _))

theorem product_exchange (ht : 0 < t) (a : ℝ) (e : Link N) {j : ℕ} (hj : 0 < j) :
    Bound e (P.product a t j) (P.k (j*t)) (j*t*(16/(G*a^2))) := by
  induction j,hj using Nat.le_induction with
  | base =>
    rw [Nat.cast_one,one_mul]
    exact P.step_exchange ht a e
  | succ j hj ih =>
    have hh : P.k (j*t+t) = KS.Kernel.comp (spatialHaar N) (P.k (j*t)) (P.k t) :=
      funext fun U => funext fun V => P.compose (by positivity) ht U V
    rw [product,KS.Kernel.power_step hj,Nat.cast_succ,add_mul,one_mul,hh,add_mul]
    exact ih.comp (P.step_exchange ht a e)

theorem approx_exchange (ht : 0 < t) (a : ℝ) (e : Link N) (j : ℕ) :
    Bound e (P.approx a t j) (P.k t) (t*(16/(G*a^2))) := by
  have hh := P.product_exchange (stepTime_pos ht j) a e (Nat.succ_pos j)
  rw [stepTime_mul] at hh
  exact hh

theorem trotter_exchange (ht : 0 < t) (a : ℝ) (e : Link N) (j : ℕ) :
    Bound e (P.trotter a t j) (P.k t) (t*(16/(G*a^2))) := by
  have h := P.approx_exchange (half_pos ht) a e j
  have hh := h.comp h.flip
  rw [← add_mul,add_halves,show KS.Kernel.comp (spatialHaar N) (P.k (t/2))
    (flip (P.k (t/2))) = P.k t from funext fun U => funext fun V => (P.half_kernel ht U V).symm] at hh
  exact hh

theorem heat_exchange (ht : 0 < t) (e : Link N) :
    Bound e (B.k t) (P.k t) (t*(16/(G*a^2))) := by
  refine ⟨B.continuous_k _,P.continuous_k _,B.nonnegative ht,P.nonnegative ht,?_⟩
  intro U V W X
  have hu := B.uniform_kernel P ht
  exact le_of_tendsto_of_tendsto
    ((hu.tendsto_at (U,V)).mul_const (P.k t W X))
    (((hu.tendsto_at (take e U W,take e V X)).mul_const
      (P.k t (take e W U) (take e X V))).const_mul _)
    (Eventually.of_forall fun j => (P.trotter_exchange ht a e j).change U V W X)

end Family
end KS.Hamiltonian.Poly
