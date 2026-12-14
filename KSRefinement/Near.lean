import KSRefinement.Windows

/-!
# Comparison on a doubled box, §4.3

Each entry is a sum over terms with a specified spatial radius about its row.
On the short terms the local field comparison in a doubled box gives a
Lipschitz estimate. The long terms may see arbitrary backgrounds, and are
bounded using exponential summability alone. Neither a path of regular
backgrounds nor a single flat frame on the torus is needed.
-/

noncomputable section
namespace KS.Decay
open Finset Real

variable {X : Type} [Fintype X] [PseudoMetricSpace X]

/-- The fields include every local degree of freedom, and may change frame
with the center a. A term is evaluated only on the two relevant fields.
Its envelope bounds both the absolute size and the response to changes of
the fields in its support. The summation type P may be infinite. -/
structure LocalTerms (H : Matrix X X ℝ) (flat : X → Matrix X X ℝ)
    (μ D M δ : ℝ) (p : ℕ) where
  P : Type
  E : Type
  [metric : PseudoMetricSpace E]
  actual : X → X → E
  reference : X → X → E
  box : ∀ a z, dist z a < 2*M →
    dist (actual a z) (reference a z) ≤ (1+M)^p * δ
  term : X → X → X → P → (X → E) → ℝ
  radius : X → X → X → P → ℝ
  envelope : X → X → X → P → ℝ
  budget : X → X → X → ℝ
  spans : ∀ a i j k, dist i j ≤ radius a i j k
  sum_actual : ∀ a i j, HasSum (fun k => term a i j k (actual a)) (H i j)
  sum_reference : ∀ a i j, HasSum (fun k => term a i j k (reference a)) (flat a i j)
  sum_budget : ∀ a i j, HasSum (fun k =>
    envelope a i j k * exp (μ * radius a i j k)) (budget a i j)
  row : ∀ a i, ∑ j, budget a i j ≤ D
  size : ∀ a i j k, |term a i j k (actual a)| + |term a i j k (reference a)| ≤
    envelope a i j k
  local_lipschitz : ∀ a i j k, dist i a < M → dist j a < M → radius a i j k ≤ M →
    ∀ r : ℝ, 0 ≤ r →
    (∀ z, dist z i ≤ radius a i j k → dist (actual a z) (reference a z) ≤ r) →
    |term a i j k (actual a) - term a i j k (reference a)| ≤ envelope a i j k * r

attribute [instance] LocalTerms.metric

namespace LocalTerms
variable {H : Matrix X X ℝ} {flat : X → Matrix X X ℝ} {μ D M δ : ℝ} {p : ℕ}
    (t : LocalTerms H flat μ D M δ p)

theorem envelope_nonneg (a i j : X) (k : t.P) : 0 ≤ t.envelope a i j k :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (t.size a i j k)

theorem budget_nonneg (a i j : X) : 0 ≤ t.budget a i j := by
  rw [← (t.sum_budget a i j).tsum_eq]
  exact tsum_nonneg fun k => mul_nonneg (t.envelope_nonneg a i j k) (exp_pos _).le

theorem term_bound (hμ : 0 < μ) (hM : 0 < M) (hδ : 0 ≤ δ)
    (a i j : X) (k : t.P) (hi : dist i a < M) (hj : dist j a < M) :
    |t.term a i j k (t.actual a) - t.term a i j k (t.reference a)| ≤
    t.envelope a i j k * exp (μ * t.radius a i j k) * ((1+M)^p * δ + exp (-μ*M)) := by
  have hw := t.envelope_nonneg a i j k
  have hd : 0 ≤ (1+M)^p * δ := by positivity
  rw [mul_add]
  by_cases h : t.radius a i j k ≤ M
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hbox (z) (hz : dist z i ≤ t.radius a i j k) :
        dist (t.actual a z) (t.reference a z) ≤ (1+M)^p * δ :=
      t.box a z ((dist_triangle z i a).trans_lt (by linarith))
    exact (t.local_lipschitz a i j k hi hj h _ hd hbox).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hw
        (one_le_exp (mul_nonneg hμ.le (dist_nonneg.trans (t.spans a i j k))))) hd)
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc, ← exp_add]
    refine (abs_sub _ _).trans ((t.size a i j k).trans (le_mul_of_one_le_right hw ?_))
    exact one_le_exp (by nlinarith)

private theorem sum_absolute {P : Type} {f g : P → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (h : ∀ k, |f k| ≤ g k) : |a| ≤ b := by
  apply le_of_tendsto_of_tendsto' (Filter.Tendsto.abs hf) hg
  intro s
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => h k)

include t in
/-- The same summability budget controls the original matrix. -/
theorem rows (hμ : 0 < μ) : Rows μ D H := by
  intro i
  refine le_trans ?_ (t.row i i)
  refine sum_le_sum fun j _ => ?_
  rw [← abs_of_pos (exp_pos (μ * dist i j)), ← abs_mul]
  apply sum_absolute ((t.sum_actual i i j).mul_left _) (t.sum_budget i i j)
  intro k
  rw [abs_mul, abs_of_pos (exp_pos _), mul_comm]
  exact mul_le_mul ((le_add_of_nonneg_right (abs_nonneg _)).trans (t.size i i j k))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (t.spans i i j k) hμ.le))
    (exp_pos _).le (t.envelope_nonneg i i j k)

include t in
theorem near (hμ : 0 < μ) (hM : 0 < M) (hδ : 0 ≤ δ) :
    ∀ a i, ∑ j, (if dist i a < M ∧ dist j a < M then |H i j - flat a i j| else 0) ≤
       D * ((1+M)^p * δ + exp (-μ*M)) := by
  intro a i
  have hd : 0 ≤ (1+M)^p * δ + exp (-μ*M) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (t.row a i) hd)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i h
    exact sum_absolute ((t.sum_actual a i j).sub (t.sum_reference a i j))
      ((t.sum_budget a i j).mul_right _) (fun k => t.term_bound hμ hM hδ a i j k h.1 h.2)
  · exact mul_nonneg (t.budget_nonneg a i j) hd

end LocalTerms
end KS.Decay
