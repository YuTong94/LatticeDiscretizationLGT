import KSRefinement.CoordinateRows

/-!
# A two-coordinate criterion for the shell perturbation

Only the all-coordinate entries of the tensors are used. No bound on
the operator norm growing like the volume is inserted into a derivative row.
-/
noncomputable section
namespace KS.Flat
open Decay Finset Real
open scoped Classical

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {n r l L : ℕ} {η θ C G D : ℝ} {f : (I → ℝ) → ℝ}
  {v : ℕ → Shell.Row I → ℝ}

def PairBound (p : I → Z) (θ C : ℝ) (l : ℕ) (f : (I → ℝ) → ℝ) :=
  ∀ n : ℕ, n ≤ l → ∀ w : Fin n → I, ∀ a b : Fin n, ∀ x,
    |coordinateValue f w x| ≤ C * exp (-θ * dist (p (w a)) (p (w b)))

theorem pair_of_slot (h : ∀ n : ℕ, n ≤ l → ∀ x, SlotDecay p θ C n f x) :
    PairBound p θ C l f := by
  intro n hn w a b x
  simpa only [coordinateValue,unit_norm,prod_const_one,mul_one,Real.norm_eq_abs] using
    h n hn x (fun k => unit (w k)) a b (w a) (w b) rfl rfl

theorem PairBound.coordinates (h : PairBound p θ C l f) (hc : 0 ≤ C)
    (hη : 0 ≤ η) (ht : l*η ≤ θ) : CoordinateBound p η C l f := by
  intro n hn w a x
  haveI : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun j => dist (p (w a)) (p (w j))) univ_nonempty
  refine (h n hn w a b x).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [wordWeight,← Real.exp_sum,exp_le_exp]
  refine le_trans ?_ (sum_le_sum (f := fun _ => -η*dist (p (w a)) (p (w b)))
    (fun j hj => mul_le_mul_of_nonpos_left (hb j hj) (neg_nonpos.mpr hη)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_neg]
  exact mul_le_mul_of_nonneg_right (neg_le_neg
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hη).trans ht)) dist_nonneg

theorem shell_rows (hη : 0 ≤ η) (ht : (r+1:ℕ)*η ≤ θ)
    (hc : 0 ≤ C) (hg : GrowthAt p η G) (hG : 1 ≤ G) (hd : C*G^r ≤ D)
    (hb : ∀ j ∈ range L, ∀ x, |v j x| ≤ Fintype.card I * D)
    (hs : ∀ j ∈ range L, ContDiff ℝ (↑(r+1:ℕ)) (v j))
    (hp : ∀ j ∈ range L, PairBound p θ C (r+1) (v j)) :
    Shell.Perturbation v L r (Fintype.card I * D) D := by
  have hD := (mul_nonneg hc (pow_nonneg (zero_le_one.trans hG) r)).trans hd
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hD,hD,hb,?_,?_⟩
  · exact fun j hj => (hs j hj).differentiable (by simp)
  intro j hj i
  exact (((hp j hj).coordinates hc hη ht).partial_rows hc (hs j hj) hg hG i).weaken hd

end KS.Flat
