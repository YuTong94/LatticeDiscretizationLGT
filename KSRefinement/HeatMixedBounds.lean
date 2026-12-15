import KSRefinement.HeatIterated

/-!
# Mixed space and time derivatives, weighted in space

One factor of inverse length is lost per spatial difference, two per
time derivative. Both the entry and row estimates retain exponential
decay, uniformly up to time zero.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U V C D : ℝ}
  {F G : Op N}


structure MixedBound (F : Op N) (U C : ℝ) : Prop where
  row : WeightedRows F U C
  point : Decays (matrix F) (1/4) U (C * (mesh N / U)^2)

theorem MixedBound.neg_sum {K : Op N} (hF : MixedBound F U C) (hG : MixedBound G U C)
    (hk : ∀ x y, matrix K x y = -(matrix F x y + matrix G x y)) :
    MixedBound K U (2*C) := by
  have he (x y : Vertex N) : |matrix K x y| ≤ |matrix F x y| + |matrix G x y| := by
    rw [hk,abs_neg]
    exact abs_add_le ..
  constructor
  · intro x
    rw [two_mul C]
    refine le_trans ?_ (add_le_add (hF.row x) (hG.row x))
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (he x y) (exp_pos _).le
  intro x y
  exact ((he x y).trans (add_le_add (hF.point x y) (hG.point x y))).trans_eq (by ring)

def mixedCost (j k : ℕ) := (2:ℝ)^k * (wordCost (j+2*k) + pointCost (j+2*k))

theorem mixedCost_pos (j k : ℕ) : 0 < mixedCost j k :=
  mul_pos (by positivity) (add_pos (wordCost_pos _) (pointCost_pos _))

theorem timeWord_mixed {l : List (Vertex N)} (hl : Steps l)
    (hu : 0 ≤ u) (ht : u ≤ 1) (k : ℕ) :
    MixedBound (timeWord k l u) (length N u)
      (mixedCost l.length k / length N u ^ (l.length + 2*k)) := by
  have hU := length_pos N hu
  induction k generalizing l with
  | zero =>
    rw [timeWord_zero,mixedCost,pow_zero,one_mul,Nat.mul_zero,Nat.add_zero]
    constructor
    · intro x
      exact (weighted_word hl hu x).trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (pointCost_pos _).le) (by positivity))
    intro x y
    exact (heat_pointwise hl hu ht x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (wordCost_pos _).le) (by positivity)) (sq_nonneg _))
      (exp_pos _).le)
  | succ k ih =>
    have hG := ih (hl.second 1)
    rw [show (second 1 l).length = (second 0 l).length by rfl] at hG
    have h := (ih (hl.second 0)).neg_sum hG (matrix_timeWord_succ k l u)
    have he : (second 0 l).length + 2*k = l.length + 2*(k+1) := by
      simp only [second,List.length_cons]
      omega
    unfold mixedCost at h ⊢
    rw [he] at h
    rw [pow_succ',mul_assoc,mul_div_assoc]
    exact h

theorem MixedBound.mass (h : MixedBound F U C) (hu : 0 < U) (hc : 0 ≤ C) (x : Vertex N) :
    RowMass (weightedRow F U x) U C := by
  refine weighted_mass hu hc (fun y => ?_) (h.row x)
  apply (h.point x y).trans
  apply mul_le_of_le_one_right (by positivity)
  rw [profile,exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (separation_nonneg _ _)) hu.le

end KS.SpatialHeat
