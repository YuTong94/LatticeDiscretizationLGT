import KSRefinement.RouteClipping

/-!
# Simultaneous maximum bound for the unrestricted physical input
-/
noncomputable section
namespace KS.Tile.Route
open MeasureTheory ProbabilityTheory Block Trial Flat Transport Set Reconstruction
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n k j : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
    {ξ : Measure (States N T n)} [IsFiniteMeasure ξ] {d : ℕ → ℝ} {μ ρ B z : ℝ}
    {v : ℕ → Jets}
open Real Finset
variable {q d₀ C : ℝ}

def limit (R : Route N T n k) (j : ℕ) := R.spacing j ^ (-1/200:ℝ)

def excess (R : Route N T n k) (i : Fin R.J) :=
  {x : R.Inputs | ∃ a, R.limit i ≤ |x i a|}

def overflow (R : Route N T n k) := ⋃ i : Fin R.J, R.excess i

theorem measurable_overflow (R : Route N T n k) : MeasurableSet R.overflow := by
  refine MeasurableSet.iUnion fun i => ?_
  rw [excess,ofPred_exists]
  exact MeasurableSet.iUnion fun a =>
    measurableSet_le measurable_const (show Measurable (fun x : R.Inputs => |x i a|) by fun_prop)

theorem below_limit {x : R.Inputs} (hx : x ∉ R.overflow) (i : Fin R.J) :
    ‖x i‖ < R.limit i := by
  apply (pi_norm_lt_iff (show 0 < R.limit i from Real.rpow_pos_of_pos (R.spacing_pos _) _)).mpr
  intro a
  rw [Real.norm_eq_abs]
  exact lt_of_not_ge (fun h => hx (mem_iUnion.mpr ⟨i,a,h⟩))

theorem level_law (R : Route N T n k) (i : Fin R.J) :
    R.joint.map (fun x => x i) = normals (R.Axes i) := by
  ext1 E hE
  rw [Measure.map_apply (measurable_pi_apply i) hE]
  change R.joint (Function.eval i ⁻¹' E) = _
  rw [← univ_pi_update_univ,joint,Measure.pi_pi,prod_eq_single i]
  · rw [Function.update_self]
    rfl
  · intro j _ hj
    simp [Function.update_of_ne hj]
  simp

theorem single_law (R : Route N T n k) (i : Fin R.J) (a : R.Axes i) :
    R.joint.map (fun x => x i a) = gaussianReal 0 1 := by
  rw [← coordinate_law a,← R.level_law i,Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _)]
  rfl

theorem excess_le (R : Route N T n k) (i : Fin R.J) :
    R.joint.real (R.excess i) ≤ levelCost (18*T/N) (1/2) (R.spacing i) := by
  have hr := R.spacing_pos i
  have ht : 0 ≤ R.limit i := Real.rpow_nonneg hr.le _
  have he : R.limit i ^ 2 = R.spacing i ^ (-1/100:ℝ) := by
    rw [limit,← Real.rpow_mul_natCast hr.le]
    norm_num
  rw [excess,ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  apply (Finset.sum_le_sum (fun a _ => gaussian_tail (R.single_law i a) ht)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,he,levelCost,
    show -(R.spacing i^(-1/100:ℝ))/2 = -(1/2:ℝ) * R.spacing i^(-1/100:ℝ) by ring,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_right (axes_bound i.isLt) zero_le_two).trans_eq (by ring)

theorem overflow_tail (h : threshold (18*T/N) (1/2) q ≤ R.final) :
    R.joint.real R.overflow ≤ rare q R.final := by
  apply (measureReal_iUnion_fintype_le (μ := R.joint) R.excess).trans
  apply (sum_le_sum (fun i _ => R.excess_le i)).trans
  rw [Fin.sum_univ_eq_sum_range (fun i => levelCost (18*T/N) (1/2) (R.spacing i))]
  exact sum_envelope (by norm_num) h (fun _ _ => le_rfl)

end KS.Tile.Route
