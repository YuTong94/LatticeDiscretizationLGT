import KSRefinement.WeightedTensor

/-!
# Exact composition of the diagonal Taylor maps

At a fixed path of child roots, multiplication of two matrices on
exponentially weighted arrays reduces to one independent sum on each
intermediate leg. The intermediate exponential weights cancel exactly.
-/

noncomputable section
namespace KS.Rooted
open Finset

variable {L : Type} {k : ℕ} {μ : ℝ} {r : L → ℕ}

def tensorMatrix (μ : ℝ) (r : L → ℕ) (P : L → L → ℝ) (x y : Fin k → L) :=
  matrix μ r (fun _ => P) x y

theorem compose_matrix {P Q R : L → L → ℝ}
    (he : ∀ i j, HasSum (fun l => P i l * Q l j) (R i j)) (x y : Fin k → L) :
    HasSum (fun z => tensorMatrix μ r P x z * tensorMatrix μ r Q z y)
      (tensorMatrix μ r R x y) := by
  let F := fun (i : Fin k) l => P (x i) l * Q l (y i)
  have h := tensor_sum (F := F) (a := fun i => R (x i) (y i))
    (fun i => he (x i) (y i))
  refine ((h.mul_left (weight μ (radius r) y)).mul_left
    (weight μ (radius r) x)⁻¹).congr_fun fun z => ?_
  simp only [tensorMatrix,matrix,tensor,F,prod_mul_distrib]
  have hw := (weight_pos μ (radius r) z).ne'
  conv_rhs => rw [← one_mul (weight μ (radius r) x)⁻¹,← mul_inv_cancel₀ hw]
  ring

namespace LiftBound

variable {n m p A B C : ℝ} {P Q R : L → L → ℝ}

theorem compose (hP : LiftBound r μ n A P) (hQ : LiftBound r μ m B Q)
    (hR : LiftBound r μ p C R) (hk : 0 < k)
    (he : ∀ i j, HasSum (fun l => P i l * Q l j) (R i j)) :
    (hQ.rows hk).op.comp (hP.rows hk).op = (hR.rows hk).op :=
  Rows.composition _ _ _ (compose_matrix he)

end LiftBound

/-- A path records the child of the coarsest root first. Length d+1
describes a positive number of steps. The scalar lift already includes
the change to the rooted tree coordinates on each end. -/
structure Hierarchy (ι Child L : Type) [Fintype Child] (r : L → ℕ) (μ s C : ℝ) where
  grouping : 2 ≤ s
  decay : 0 < μ
  constant : 0 ≤ C
  count : (Fintype.card Child : ℝ) = s^3
  lift : ι → ℕ → (d : ℕ) → (Fin (d+1) → Child) → L → L → ℝ
  estimate : ∀ a m d w, LiftBound r μ (s^(d+1)) C (lift a m d w)
  extend : ∀ a m d w (c : Child) i j,
    HasSum (fun l => lift a m d w i l * lift a (m+(d+1)) 0 (fun _ => c) l j)
      (lift a m (d+1) (Fin.cons c w) i j)

namespace Hierarchy
variable {ι Child : Type} [Fintype Child] {s C : ℝ} (H : Hierarchy ι Child L r μ s C)

def along (hk : 0 < k) (a : ι) (m d : ℕ) (w : Fin (d+1) → Child) :
    Coeff L k →L[ℝ] Coeff L k :=
  ((H.estimate a m d w).rows hk).op

theorem along_bound (hk : 0 < k) (a : ι) (m d : ℕ) (w : Fin (d+1) → Child)
    (x : Coeff L k) :
    ‖H.along hk a m d w x‖ ≤
      prefactor H.decay k * C^k * ((s^(d+1))^(-2:ℝ))^k * ‖x‖ :=
  (H.estimate a m d w).norm_le hk x

theorem along_extend (hk : 0 < k) (a : ι) (m d : ℕ) (w : Fin (d+1) → Child)
    (c : Child) (x : Coeff L k) :
    H.along hk a (m+(d+1)) 0 (fun _ => c) (H.along hk a m d w x) =
    H.along hk a m (d+1) (Fin.cons c w) x := by
  exact DFunLike.congr_fun (LiftBound.compose (H.estimate a m d w)
    (H.estimate a (m+(d+1)) 0 (fun _ => c)) (H.estimate a m (d+1) (Fin.cons c w))
    hk (H.extend a m d w c)) x

end Hierarchy
end KS.Rooted
