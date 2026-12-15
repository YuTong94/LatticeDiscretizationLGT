import KSRefinement.HeatComparisonGradient

/-!
# Integrated heat restriction errors

The singular cost of a derivative on the commutator is integrable
at the upper endpoint. This compares the mild equations directly.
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

def convError (M m : ℕ) [NeZero M] (q : ℝ → Data N) (t : ℝ) :=
  sample M N m (Flow.picard (P N) q t) -
    Flow.picard (P M) (fun u => sample M N m (q u)) t

theorem convError_eq (ht : 0 ≤ t) (hc : ContinuousOn q (Icc 0 t)) :
    convError M m q t = ∫ u in (0:ℝ)..t, commutator M m (t-u) (q u) := by
  have h₁ := (sample M N m).continuous.comp_continuousOn (P_reverse hc t)
  have h₂ := (sample M N m).continuous.comp_continuousOn hc
  rw [convError,Flow.picard,← (sample M N m).intervalIntegral_comp_comm (conv_integrable hc ht)]
  exact (intervalIntegral.integral_sub (h₁.intervalIntegrable_of_Icc ht)
    (conv_integrable h₂ ht)).symm

theorem convError_bound (hn : N = M*m) (ht : 0 < t) (ht' : t ≤ 1)
    (hc : ContinuousOn q (Icc 0 t)) (hq : ∀ u ∈ Ioo 0 t, Slope (q u) A) (hb : step b) :
    para b t (convError M m q t) ≤ 49 * comparisonCost * A * mesh M * t := by
  have h₁ := (sample M N m).continuous.comp_continuousOn (P_reverse hc t)
  have h₂ := P_reverse ((sample M N m).continuous.comp_continuousOn hc) t
  have hi : IntervalIntegrable (fun u => commutator M m (t-u) (q u)) volume 0 t :=
    (h₁.sub h₂).intervalIntegrable_of_Icc ht.le
  have hv : ‖convError M m q t‖ ≤ comparisonCost * A * mesh M * t := by
    rw [convError_eq ht.le hc]
    exact integral_constant ht (fun _ hu => (hq _ hu).compare hn (sub_nonneg.mpr hu.2.le))
  have hg : ‖D b (convError M m q t)‖ ≤ 2*(24*comparisonCost*A*mesh M)*t^(1/2:ℝ) := by
    rw [convError_eq ht.le hc,← (D b).intervalIntegral_comp_comm hi]
    exact integral_sqrt ht (fun _ hu => (hq _ hu).commutator_gradient hn hb
      (sub_pos.mpr hu.2) ((sub_le_self _ hu.1.le).trans ht'))
  refine (add_le_add hv (mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg ht.le (1/2)))).trans_eq ?_
  rw [mul_left_comm (t^(1/2:ℝ)),← Real.rpow_add ht,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  ring

theorem Forced.sampled (h : Forced Y q (Icc d t))
    (ht : d ≤ t) :
    sample M N m (Y t) = P M (t-d) (sample M N m (Y d)) +
      Flow.picard (P M) (fun u => sample M N m (q (u+d))) (t-d) +
        (commutator M m (t-d) (Y d) + convError M m (fun u => q (u+d)) (t-d)) := by
  rw [h.duhamel ht,map_add,commutator,convError]
  abel

end KS.SpatialFlow
