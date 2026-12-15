import KSRefinement.PositiveRoot

/-!
# Exponential estimates for solving the square-root equation

A weighted supremum bound for the right-hand side transfers to the
solution for any exponent function whose increments are bounded by the
weight of the inverse. This includes the separation of the two indices.
-/
noncomputable section
namespace KS.Decay
open Finset Real
open scoped Matrix
variable {X : Type} [Fintype X] [PseudoMetricSpace X]
  {A : Matrix X X ℝ} {η C U W ρ G : ℝ}

theorem Rows.entry (h : Rows η C A) (i j : X) :
    exp (η*dist i j)*|A i j| ≤ C :=
  (single_le_sum (f := fun k => exp (η*dist i k)*|A i k|)
    (fun _ _ => by positivity) (mem_univ j)).trans (h i)

theorem Rows.envelope (h : Rows η C A) {x F : X → ℝ} (hu : 0 ≤ U)
    (hf : ∀ p q, F p ≤ η * dist p q + F q)
    (hx : ∀ q, exp (F q)*|x q| ≤ U) (p : X) :
    exp (F p)*|(A *ᵥ x) p| ≤ C*U := by
  rw [Matrix.mulVec,dotProduct]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (exp_pos _).le).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h p) hu)
  rw [sum_mul]
  refine sum_le_sum fun q _ => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hf p q)) (by positivity)).trans ?_
  rw [exp_add, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (hx q) (by positivity)

theorem rows_of_entries (hg : ∀ i : X, ∑ j, exp (-ρ*dist i j) ≤ G)
    (hc : 0 ≤ C) (ha : ∀ i j, exp (2*ρ*dist i j)*|A i j| ≤ C) :
    Rows ρ (G*C) A := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hg i) hc)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha i j) (exp_pos _).le)
  rw [← mul_assoc,← exp_add,show -ρ*dist i j + 2*ρ*dist i j = ρ*dist i j by ring]

omit [Fintype X] in
theorem pair_increment (hr : 0 ≤ ρ) (p q : X × X) :
    2*ρ*dist p.1 p.2 ≤ 4*ρ*dist p q + 2*ρ*dist q.1 q.2 := by
  have ha : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left ..
  have hb : dist q.2 p.2 ≤ dist p q := by rw [dist_comm,Prod.dist_eq]; exact le_max_right ..
  have he : dist p.1 p.2 ≤ 2*dist p q + dist q.1 q.2 := by
    linarith [dist_triangle p.1 q.1 p.2,dist_triangle q.1 q.2 p.2]
  nlinarith

variable [DecidableEq X] {S T : Matrix X X ℝ} {D : ℝ}

/-- Fixed rates and costs for any two positive roots in the same class. -/
structure RootControl (X : Type) [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (η U D ρ G W : ℝ) : Prop where
  rate : 0 < ρ
  le : 4*ρ ≤ η
  size : 0 < U
  invSize : 0 < D
  volume : 0 < G
  cost : 0 < W
  growth : ∀ i : X, ∑ j, exp (-ρ*dist i j) ≤ G
  inverse : ∀ S T : Matrix X X ℝ, RootBound η U D S → RootBound η U D T →
    Rows (4*ρ) W (sylvester S T)⁻¹

namespace RootControl
variable (h : RootControl X η U D ρ G W)
include h

theorem exponent : 0 < η := by linarith [h.rate,h.le]

theorem solve (hs : RootBound η U D S) (ht : RootBound η U D T) {x y : X × X → ℝ}
    (he : sylvester S T *ᵥ x = y) : x = (sylvester S T)⁻¹ *ᵥ y := by
  have hg := (hs.pair ht h.exponent.le h.invSize).1
  have hd := h.invSize
  rw [← he,Matrix.mulVec_mulVec,hg.inv_mul (by positivity),Matrix.one_mulVec]

theorem transfer (hs : RootBound η U D S) (ht : RootBound η U D T)
    {M : Matrix X X ℝ} (he : sylvester S T *ᵥ entries M = entries A)
    (hc : 0 ≤ C) (ha : Rows η C A) : Rows ρ (G*(W*C)) M := by
  refine rows_of_entries h.growth (mul_nonneg h.cost.le hc) ?_
  intro i j
  have he' : 2*ρ ≤ η := by linarith [h.rate,h.le]
  have hx (q : X × X) : exp (2*ρ*dist q.1 q.2)*|entries A q| ≤ C :=
    (ha.restrict he').entry _ _
  have hb := (h.inverse S T hs ht).envelope (F := fun p => 2*ρ*dist p.1 p.2)
    hc (pair_increment h.rate.le) hx (i,j)
  rw [← h.solve hs ht he] at hb
  exact hb

theorem difference (hs : RootBound η U D S) (ht : RootBound η U D T)
    (hc : 0 ≤ C) (ha : Rows η C (S*S-T*T)) : Rows ρ (G*(W*C)) (S-T) := by
  apply h.transfer hs ht _ hc ha
  rw [sylvester_matrix,transpose_posDef ht.pos,Matrix.mul_sub,Matrix.sub_mul]
  rw [sub_add_sub_cancel]

end RootControl
end KS.Decay
