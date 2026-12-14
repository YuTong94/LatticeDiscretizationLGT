import KSRefinement.Refinement

/-!
# Local comparison at the uniform rates of the chart theorem
The two matrices can be computed from different fields. Outside the ball
they can disagree arbitrarily, subject to their separate forward estimates.
-/
noncomputable section
namespace KS.Decay
open Real Finset
variable {X : Type} [Fintype X] [PseudoMetricSpace X]
  {μ η V g C D : ℝ} {A B : Matrix X X ℝ}

theorem Rows.restrict (h : Rows μ C A) (hη : η ≤ μ) : Rows η C A := by
  intro i
  refine le_trans (sum_le_sum fun j _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hη dist_nonneg)) (abs_nonneg _)

theorem Rows.difference (h : Rows μ C A) (k : Rows μ D B) : Rows μ (C+D) (A-B) := by
  intro i
  refine le_trans ?_ (add_le_add (h i) (k i))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add, Matrix.sub_apply]
  exact mul_le_mul_of_nonneg_left (abs_sub ..) (exp_pos _).le

def Rows.toRow (h : Rows μ C A) (hC : 0 ≤ C) : KS.Locality.Row X X μ :=
  ⟨fun i j => A i j, dist, C, hC, h⟩

theorem Rows.product (h : Rows μ C A) (k : Rows μ D B)
    (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hD : 0 ≤ D) : Rows μ (C*D) (A*B) :=
  fun i => KS.Locality.matrix_product (h.toRow hC) (k.toRow hD) hμ
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) i

variable [DecidableEq X]

theorem Controlled.local_change (h : Controlled η V g A) (k : Controlled η V g B)
    (hg : 0 < g) (hη : 0 ≤ η) (hV : 0 < V) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ra : Rows η C A) (rb : Rows η D B) (x : X) (R : ℝ)
    (hloc : ∀ i j, dist x i < R → dist x j < R → A i j = B i j) :
    ∑ z, |A⁻¹ x z - B⁻¹ x z| ≤ V/(g/2) * (D+C) * (V/(g/2)) * exp (-(η*R)) :=
  KS.Locality.resolvent_local (h.row hV hg) (k.row hV hg)
    ((rb.difference ra).toRow (add_nonneg hD hC)) hη
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    A B h.at_zero.2.1 k.at_zero.1 rfl x R hloc

/-- The conventional resolvent majorant, with one numerator for all shifts. -/
theorem Controlled.one_add (h : Controlled η V g A) (hg : 0 < g) (hV : 0 < V)
    {u : ℝ} (hu : 0 ≤ u) :
    Rows η ((V / min 1 (g/2)) / (1+u)) (shift A u)⁻¹ := by
  have hm : 0 < min 1 (g/2) := lt_min one_pos (by positivity)
  apply (h u hu).2.2.enlarge
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hx := mul_le_mul_of_nonneg_right (min_le_left 1 (g/2)) hu
  have ht := min_le_right 1 (g/2)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add ht hx) hV.le]

end KS.Decay
