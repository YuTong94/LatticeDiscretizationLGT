import KSRefinement.SpatialPicard

/-!
# A continuous bootstrap norm for the first nonlinear correction
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Wilson Finset
variable {f g : Data N} {a : Vertex N} {L C : ℝ}
open Set MeasureTheory
variable {Y Z q w : ℝ → Data N} {s : Set ℝ} {d r : ℝ}
open Real
variable {K τ : ℝ}

abbrev Directions (N : ℕ) := {a : Vertex N // step a}

def para (a : Vertex N) (t : ℝ) (f : Data N) := Flow.parabolicNorm (D a) t f

theorem para_value (a : Vertex N) (ht : 0 ≤ t) (f : Data N) :
    ‖f‖ ≤ para a t f :=
  le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg ht _) (norm_nonneg _))

theorem para_grad (a : Vertex N) (t : ℝ) (f : Data N) :
    t^(1/2:ℝ) * ‖D a f‖ ≤ para a t f := le_add_of_nonneg_left (norm_nonneg _)

theorem para_add (a : Vertex N) (ht : 0 ≤ t) (f g : Data N) :
    para a t (f+g) ≤ para a t f + para a t g := by
  simp only [para,Flow.parabolicNorm,map_add]
  rw [add_add_add_comm ‖f‖,← mul_add]
  exact add_le_add (norm_add_le ..)
    (mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.rpow_nonneg ht _))

theorem para_cont (a : Vertex N) (h : ContinuousOn Y s) (hc : ContinuousOn (fun t => t-d) s) :
    ContinuousOn (fun t => para a (t-d) (Y t)) s :=
  h.norm.add ((hc.rpow_const (fun _ _ => Or.inr (by norm_num))).mul
    (((D a).continuous.comp_continuousOn h).norm))

theorem weighted_cont (a : Vertex N) (h : ContinuousOn Y s) :
    ContinuousOn (fun t => weighted a t (Y t)) s := by
  have hp : ContinuousOn (fun t => para a t (Y t)) s := by
    simpa using para_cont a h
      (show ContinuousOn (fun t => t-(0:ℝ)) s from continuousOn_id.sub continuousOn_const)
  exact ((continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))).mul hp).add
    (continuousOn_const.mul h.norm)

theorem weighted_zero (a : Vertex N) (t : ℝ) : weighted a t 0 = 0 := by
  simp [weighted,Flow.parabolicNorm]

theorem weighted_add (a : Vertex N) (ht : 0 ≤ t) (f g : Data N) :
    weighted a t (f+g) ≤ weighted a t f + weighted a t g := by
  have hp := mesh_pos N
  unfold weighted
  rw [add_add_add_comm (t^(3/100:ℝ)*_),← mul_add,← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (para_add _ ht _ _) (by positivity))
    (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity))

theorem weighted_le_para (a : Vertex N) (ht : 0 ≤ t) (ht' : t ≤ 1) (f : Data N) :
    weighted a t f ≤ 2 * para a t f := by
  rw [weighted,two_mul]
  have hh := para_value a ht f
  exact add_le_add
    (mul_le_of_le_one_left ((norm_nonneg _).trans hh)
      (Real.rpow_le_one ht ht' (by norm_num)))
    ((mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one (mesh_pos N).le (mesh_le N) (by norm_num))).trans hh)

theorem unweight {x y : ℝ} (ht : 0 < t) (h : t^x*y ≤ B) :
    y ≤ B*t^(-x) := by
  rw [Real.rpow_neg ht.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact h

def SmallCorrection (f : Data N) (t A : ℝ) :=
  ∀ a, step a → weighted a t f ≤ A

theorem SmallCorrection.physical (h : SmallCorrection f t A) (ht : 0 ≤ t) :
    ‖f‖ ≤ A * mesh N^(-3/50:ℝ) := by
  rw [neg_div]
  apply unweight (mesh_pos N)
  have hh := (norm_nonneg _).trans (para_value (axis 0) ht f)
  exact (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg ht _) hh)).trans (h _ (step_axis 0))

theorem SmallCorrection.bound (h : SmallCorrection f t A) (ht : 0 < t)
    (ha : step a) : para a t f ≤ A*t^(-3/100:ℝ) := by
  rw [neg_div]
  apply unweight ht
  have hp := mesh_pos N
  exact (le_add_of_nonneg_right
    (mul_nonneg (Real.rpow_nonneg hp.le _) (norm_nonneg _))).trans (h a ha)

theorem SmallCorrection.value (h : SmallCorrection f t A) (ht : 0 < t) :
    ‖f‖ ≤ A*t^(-3/100:ℝ) :=
  (para_value _ ht.le f).trans (h.bound ht (step_axis 0))

theorem SmallCorrection.gradient (h : SmallCorrection f t A) (ht : 0 < t) :
    Slope f (A*t^(-53/100:ℝ)) := by
  intro a ha
  have hh := unweight ht ((para_grad a t f).trans (h.bound ht ha))
  rw [mul_assoc,← Real.rpow_add ht,show (-3/100:ℝ) + -(1/2) = -53/100 by norm_num] at hh
  exact hh

end KS.SpatialFlow
