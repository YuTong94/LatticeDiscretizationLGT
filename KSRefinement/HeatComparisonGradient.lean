import KSRefinement.SpatialStrideDerivative

/-!
# Restriction commutator with a differentiated heat kernel

Split in two equal times. On the first term the derivative is
on the coarse heat kernel. On the other term the signed coarse
difference becomes a stride before the fine heat evolution.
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
variable {b : Vertex M}

def commutator (M m : ℕ) [NeZero M] (t : ℝ) (f : Data N) :=
  sample M N m (P N t f) - P M t (sample M N m f)

theorem commutator_diff (hn : N = M*m) (he : aligned N m b = m • a)
    (u : ℝ) (f : Data N) :
    D b (commutator M m (u+u) f) =
      commutator M m u (P N u (longD M m a f)) +
        D b (P M u (commutator M m u f)) := by
  simp only [commutator,P_add,map_sub,D_heat,D_sample hn he]
  simp only [longD_heat]
  abel

theorem Slope.commutator_gradient (h : Slope f A) (hn : N = M*m) (hb : step b)
    (ht : 0 < t) (ht' : t ≤ 1) :
    ‖D b (commutator M m t f)‖ ≤
      24 * comparisonCost * A * mesh M * t^(-(1/2):ℝ) := by
  obtain ⟨a,ha,he⟩ := paired_step hn hb
  have ha' := h.nonneg
  have hp := half_pos ht
  have hu := (half_lt_self ht).le.trans ht'
  have hm := mesh_pos M
  have hh := comparisonCost_pos
  have hg : Slope (P N (t/2) (longD M m a f)) (3*(t/2)^(-(1/2):ℝ)*A) := by
    intro c hc
    exact (heatDerivative hc hp hu _).trans (mul_le_mul_of_nonneg_left
      ((longD_norm hn a f).trans (h _ ha)) (by positivity))
  rw [show t = t/2+t/2 by ring,commutator_diff hn he,add_halves]
  refine (norm_add_le ..).trans ((add_le_add (hg.compare hn hp.le)
    ((heatDerivative hb hp hu _).trans (mul_le_mul_of_nonneg_left
      (h.compare hn hp.le) (by positivity)))).trans ?_)
  have hv := half_power ht (by norm_num : (-2:ℝ) ≤ -(1/2))
  calc
    _ = 6 * comparisonCost * A * mesh M * (t/2)^(-(1/2):ℝ) := by ring
    _ ≤ 6 * comparisonCost * A * mesh M * (4 * t^(-(1/2):ℝ)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

theorem Slope.commutator_para (h : Slope f A) (hn : N = M*m) (hb : step b)
    (ht : 0 < t) (ht' : t ≤ 1) :
    para b t (commutator M m t f) ≤ 25 * comparisonCost * A * mesh M := by
  refine (add_le_add (h.compare hn ht.le)
    (mul_le_mul_of_nonneg_left (h.commutator_gradient hn hb ht ht')
      (Real.rpow_nonneg ht.le (1/2)))).trans_eq ?_
  rw [mul_left_comm (t^(1/2:ℝ)),← Real.rpow_add ht,add_neg_cancel,Real.rpow_zero]
  ring

end KS.SpatialFlow
