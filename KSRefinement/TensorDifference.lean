import KSRefinement.DiagonalProduct

/-!
# Comparing the one-step diagonals

Replace one leg at a time. Each summand contains one difference kernel,
k−1 bounded kernels, and the same maximum-radius weight as the original
tensor. The difference bound therefore enters linearly, including when
the two cutoffs agree exactly.
-/

noncomputable section
namespace KS.Rooted
open Real Finset

variable {I J L : Type} {k : ℕ} {μ n C D : ℝ} {r : L → ℕ}

theorem Rows.compare (P Q : Rows I J) (hC : 0 ≤ C)
    (he : ∀ i, Mass (fun j => |P.val i j - Q.val i j|) C) (v : Array₁ I) :
    ‖P.op v - Q.op v‖ ≤ C * ‖v‖ := by
  let R : Rows I J := ⟨fun i j => P.val i j - Q.val i j,C,hC,he⟩
  have h : P.op v - Q.op v = R.op v := by
    apply lp.ext
    funext j
    rw [FunLike.coe_sub,Pi.sub_apply]
    apply ((P.apply v j).sub (Q.apply v j)).unique
    exact (R.apply v j).congr_fun fun i => (mul_sub _ _ _).symm
  rw [h]
  exact R.op_bound v

def changeLeg (P Q : L → L → ℝ) (j i : Fin k) : L → L → ℝ :=
  if i = j then P-Q else if i < j then Q else P

private theorem telescope (P Q : L → L → ℝ) (x y : Fin k → L) :
    tensorMatrix μ r P x y - tensorMatrix μ r Q x y =
      ∑ j : Fin k, matrix μ r (changeLeg P Q j) x y := by
  let f := fun (l : ℕ) (i : Fin k) => if i.val < l then Q (x i) (y i) else P (x i) (y i)
  let g := fun l => ∏ i, f l i
  have step (j : Fin k) :
      g j.val - g (j.val+1) = ∏ i, changeLeg P Q j i (x i) (y i) := by
    let h := fun i => changeLeg P Q j i (x i) (y i)
    have h₁ : ∏ i ∈ univ.erase j, f j.val i = ∏ i ∈ univ.erase j, h i := by
      apply prod_congr rfl
      intro i hi
      simp only [f,h,changeLeg,ite_eq_right (mem_erase.mp hi).1,Fin.lt_def]
      split <;> rfl
    have h₂ : ∏ i ∈ univ.erase j, f (j.val+1) i = ∏ i ∈ univ.erase j, h i := by
      apply prod_congr rfl
      intro i hi
      have hij := (mem_erase.mp hi).1
      have he : i.val < j.val + 1 ↔ i.val < j.val := by omega
      simp only [f,h,changeLeg,ite_eq_right hij,Fin.lt_def,he]
      split <;> rfl
    change (∏ i, f j.val i) - (∏ i, f (j.val+1) i) = ∏ i, h i
    rw [← mul_prod_erase _ (f j.val) (mem_univ j),
      ← mul_prod_erase _ (f (j.val+1)) (mem_univ j),h₁,h₂,← sub_mul,
      ← mul_prod_erase _ h (mem_univ j)]
    congr 1
    simp [f,h,changeLeg]
  have he : (∑ j : Fin k, (g j.val - g (j.val+1))) = g 0 - g k := by
    exact (Fin.sum_univ_eq_sum_range (fun i => g i - g (i+1)) k).trans (sum_range_sub' g k)
  simp_rw [step] at he
  have h₀ : g 0 = ∏ i, P (x i) (y i) := by simp [g,f]
  have hk : g k = ∏ i, Q (x i) (y i) := by simp [g,f]
  rw [h₀,hk] at he
  simp only [tensorMatrix,matrix,← mul_sum,← mul_sub,he]

variable {P Q : L → L → ℝ}

private theorem leg_mass (hP : LiftBound r μ n C P) (hQ : LiftBound r μ n C Q)
    (hD : LiftBound r μ n D (P-Q)) (hk : 0 < k) (j : Fin k) (x : Fin k → L) :
    Mass (fun y => |matrix μ r (changeLeg P Q j) x y|)
      (prefactor hP.decay k * (D * C^(k-1)) * (n^(-2:ℝ))^k) := by
  let c := fun i : Fin k => if i = j then D else C
  have hm (i : Fin k) : LiftBound r μ n (c i) (changeLeg P Q j i) := by
    by_cases h : i = j
    · simpa only [changeLeg,c,ite_eq_left h] using hD
    simp only [changeLeg,c,ite_eq_right h]
    split
    · exact hQ
    exact hP
  have hc : (∏ i, c i) = D * C^(k-1) := by
    rw [← mul_prod_erase _ c (mem_univ j)]
    have e : ∏ i ∈ univ.erase j, c i = ∏ _i ∈ univ.erase j, C :=
      prod_congr rfl fun _ hi => ite_eq_right (mem_erase.mp hi).1
    simp [e,c,card_erase_of_mem]
  rw [← hc]
  exact row_tensor hk hP.decay hP.scale hm x

theorem LiftBound.difference (hP : LiftBound r μ n C P) (hQ : LiftBound r μ n C Q)
    (hD : LiftBound r μ n D (P-Q)) (hk : 0 < k) (v : Coeff L k) :
    ‖(hP.rows hk).op v - (hQ.rows hk).op v‖ ≤
      k * (prefactor hP.decay k * (D * C^(k-1)) * (n^(-2:ℝ))^k) * ‖v‖ := by
  have hp := prefactor_nonneg hP.decay k
  have hn := zero_lt_two.trans_le hP.scale
  have hd := hD.constant
  have hc := hP.constant
  apply Rows.compare _ _ (by positivity)
  intro x
  have hh := Mass.sum (s := univ) (F := fun j y => |matrix μ r (changeLeg P Q j) x y|)
    (a := fun _ => prefactor hP.decay k * (D * C^(k-1)) * (n^(-2:ℝ))^k)
    fun j _ => leg_mass hP hQ hD hk j x
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine hh.smaller (fun _ => abs_nonneg _) fun y => ?_
  change |tensorMatrix μ r P x y - tensorMatrix μ r Q x y| ≤ _
  rw [telescope]
  exact Finset.abs_sum_le_sum_abs _ _

end KS.Rooted
