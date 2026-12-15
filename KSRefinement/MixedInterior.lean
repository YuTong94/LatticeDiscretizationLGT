import KSRefinement.MixedSylvester

/-!
# The inverse on pairs preserves an interior row estimate

The two sums of exponential tails are taken on separate spaces. A
third part of the rate moves the interior weight in the first space.
-/
noncomputable section
namespace KS.Decay.Mixed
open Real Finset Matrix
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [PseudoMetricSpace X]
  [PseudoMetricSpace Y] [PseudoMetricSpace Z] {p : X → Z} {z : Z} {R η ρ C G W : ℝ}
  {H : Matrix (X × Y) (X × Y) ℝ} {A B : Matrix X Y ℝ}

theorem entry_weight (hh : Rows (4*ρ) W H)
    (hp : ∀ i j, dist (p i) (p j) = dist i j)
    (he : 0 ≤ η) (hl : η ≤ ρ) (z : Z) (R : ℝ) (i : X) (j : Y) (l : X) (m : Y) :
    innerWeight z R η (p i) * |H (i,j) (l,m)| ≤
      exp (-ρ * dist i l) * exp (-ρ * dist m j) * W * innerWeight z R η (p l) := by
  have h := hh.entry (i,j) (l,m)
  rw [Prod.dist_eq] at h
  dsimp only at h
  have hm := innerWeight_move z R he hl (p i) (p l)
  rw [hp] at hm
  refine (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ exp (-ρ * dist i l)*exp (-ρ * dist m j)))) (innerWeight_pos ..).le
  rw [← mul_assoc,← exp_add,← exp_add]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (abs_nonneg _)
  have hr := he.trans hl
  rw [dist_comm m j]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (dist i l) (dist j m)) hr,
    mul_le_mul_of_nonneg_left (le_max_right (dist i l) (dist j m)) hr,
    mul_nonneg hr (dist_nonneg (x := i) (y := l))]

theorem pair_apply (hh : Rows (4*ρ) W H) (hw : 0 ≤ W)
    (hp : ∀ i j, dist (p i) (p j) = dist i j)
    (he : 0 ≤ η) (hl : η ≤ ρ) (hc : 0 ≤ C) (hg : 0 ≤ G)
    (hx : ∀ i : X, ∑ j, exp (-ρ * dist i j) ≤ G)
    (hy : ∀ i : Y, ∑ j, exp (-ρ * dist i j) ≤ G)
    (h : InteriorRows p z R η C A) (hb : entries B = H *ᵥ entries A) :
    InteriorRows p z R η (G*(G*W*C)) B := by
  intro i
  have h₁ (j : Y) : B i j = ∑ r : X × Y, H (i,j) r * A r.1 r.2 := congrFun hb (i,j)
  have h₂ (l : X) (m : Y) :
      ∑ j, innerWeight z R η (p i) * |H (i,j) (l,m) * A l m| ≤
        exp (-ρ * dist i l) * (G*W*(innerWeight z R η (p l)*|A l m|)) := by
    calc
      _ ≤ ∑ j, exp (-ρ * dist m j) *
          (exp (-ρ*dist i l)*W*(innerWeight z R η (p l)*|A l m|)) := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul,← mul_assoc]
        refine (mul_le_mul_of_nonneg_right (entry_weight hh hp he hl z R i j l m)
          (abs_nonneg _)).trans_eq ?_
        ring
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (hy m)
          (by have := innerWeight_pos z R η (p l); positivity)).trans_eq (by ring)
  rw [mul_sum]
  calc
    _ ≤ ∑ j : Y, ∑ r : X × Y,
        innerWeight z R η (p i) * |H (i,j) r * A r.1 r.2| := by
      refine sum_le_sum fun j _ => ?_
      rw [h₁,← mul_sum]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (innerWeight_pos ..).le
    _ ≤ ∑ l : X, exp (-ρ*dist i l) * (G*W*C) := by
      rw [sum_comm,Fintype.sum_prod_type]
      refine sum_le_sum fun l _ => (sum_le_sum fun m _ => h₂ l m).trans ?_
      rw [← mul_sum,← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h l) (by positivity))
        (exp_pos _).le
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hx i) (by positivity)

end KS.Decay.Mixed
