import KSRefinement.GaussianCoefficient

/-!
# Independent coordinates for every diagonal product

A tree edge in a fine row already evaluates to zero. We also restrict
the input columns to non-tree edges. At intermediate origins the two
restrictions are compatible, so equality of products survives.
-/

noncomputable section
namespace KS.Cover
open Rooted
open scoped Classical

variable {μ C n α : ℝ} {s : ℕ} {ι : Type}
  {P Q R : Component → Component → ℝ}

def independent (P : Component → Component → ℝ) (i j : Component) :=
  if onTree j.1 then 0 else P i j

theorem independent_le (P : Component → Component → ℝ) (i j : Component) :
    |independent P i j| ≤ |P i j| := by
  rw [independent]
  split
  · rw [abs_zero]
    exact abs_nonneg _
  exact le_rfl

theorem independent_bound (hp : LiftBound radius μ n C P) :
    LiftBound radius μ n C (independent P) := by
  refine ⟨hp.decay,hp.scale,hp.constant,fun i => ⟨?_,?_⟩⟩
  · exact (hp.leg i).plain.smaller (fun _ => abs_nonneg _) (independent_le P i)
  exact (hp.leg i).weighted.smaller (fun _ => mul_nonneg (weight_pos _ _ _).le (abs_nonneg _))
    (fun j => mul_le_mul_of_nonneg_left (independent_le P i j) (weight_pos _ _ _).le)

theorem independent_sub (P Q : Component → Component → ℝ) :
    independent P - independent Q = independent (P-Q) := by
  funext i j
  simp only [independent,Pi.sub_apply]
  split <;> simp

theorem independent_product (hq : ∀ i j, onTree i.1 → Q i j = 0)
    (h : ∀ i j, HasSum (fun e => P i e * Q e j) (R i j)) (i j : Component) :
    HasSum (fun e => independent P i e * independent Q e j) (independent R i j) := by
  by_cases hj : onTree j.1
  · simp only [independent,ite_eq_left hj,mul_zero]
    exact hasSum_zero
  rw [independent,ite_eq_right hj]
  refine (h i j).congr_fun fun e => ?_
  by_cases he : onTree e.1
  · simp only [independent,ite_eq_left he,hq _ _ he,zero_mul,mul_zero]
  simp only [independent,ite_eq_right he,ite_eq_right hj]

namespace GaussianLifts

variable (G : GaussianLifts ι s α C) (H : GaussianLifts (ι × Bool) s α C)

theorem vanishes (hm : 0 < μ) (hg : μ < α) (a : ι) (m d : ℕ)
    (w : Fin (d+1) → Child s) (i j : Component) (hi : onTree i.1) :
    (G.hierarchy hm hg).lift a m d w i j = 0 := by
  change color (G.scalar a m d w) i j = _
  rw [color]
  split
  · exact onTree_zero _ hi
  rfl

def coordinates (hm : 0 < μ) (hg : μ < α) :
    Hierarchy ι (Child s) Component radius μ (s:ℝ) (treeConstant α μ * C) where
  grouping := (G.hierarchy hm hg).grouping
  decay := hm
  constant := (G.hierarchy hm hg).constant
  count := (G.hierarchy hm hg).count
  lift a m d w := independent ((G.hierarchy hm hg).lift a m d w)
  estimate a m d w := independent_bound ((G.hierarchy hm hg).estimate a m d w)
  extend a m d w c := independent_product (G.vanishes hm hg _ _ _ _)
    ((G.hierarchy hm hg).extend a m d w c)

theorem coordinates_compared (hm : 0 < μ) (hg : μ < α) (h : H.Close) :
    (H.coordinates hm hg).Compared := by
  obtain ⟨K,hk,hK⟩ := H.compared hm hg h
  refine ⟨K,hk,fun a m c => ?_⟩
  dsimp only [coordinates]
  rw [independent_sub]
  exact independent_bound (hK a m c)

end GaussianLifts
end KS.Cover
