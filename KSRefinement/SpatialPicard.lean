import KSRefinement.SpatialDuhamel

/-!
# The quadratic Picard term with the mesh-scale endpoint

The heat tests at regularized times give a second estimate at times
below the squared mesh. Together the bounds control an initial norm
that is continuous down to zero and keeps the links in their chart.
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
variable {I : Type} [Fintype I] {Q : Stencil N I} {τ : ℝ}

def secondFlow (Q : Stencil N I) (f : Data N) (t : ℝ) :=
  Flow.picard (P N) (fun u => Q.eval (P N u f)) t

def weighted (a : Vertex N) (t : ℝ) (f : Data N) :=
  t^(3/100:ℝ) * Flow.parabolicNorm (D a) t f + mesh N^(3/50:ℝ) * ‖f‖

theorem Prepared.second_later (h : Prepared Q f A) (ha : step a)
    (ht : 0 < t) (hw : 0 ≤ τ) (ht' : t+τ ≤ 1) :
    (t+τ)^(1/5:ℝ) * Flow.parabolicNorm (D a) (t+τ) (P N τ (secondFlow Q f t)) ≤
      750 * A^2 * t^(17/100:ℝ) := by
  have hd := h.quad.quadraticData
  have hv := hd.picard_bound ht hw ht'
  have hg := hd.picard_gradient (heatDerivative ha) (by norm_num) ht hw ht'
  have hs : 0 < t+τ := by positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add hv hg) (Real.rpow_nonneg hs.le (1/5))).trans ?_
  rw [Real.rpow_neg hs.le]
  have hn : (t+τ)^(1/5:ℝ) ≠ 0 := by positivity
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ (t+τ)^(1/5:ℝ) * A^2 * t^(17/100:ℝ) by positivity]

theorem Prepared.second_now (h : Prepared Q f A) (ha : step a)
    (ht : 0 < t) (ht' : t ≤ 1) :
    t^(3/100:ℝ) * Flow.parabolicNorm (D a) t (secondFlow Q f t) ≤ 750 * A^2 := by
  have he := h.second_later ha ht le_rfl (by simpa using ht' : t+0 ≤ 1)
  rw [add_zero,P_zero,show (1/5:ℝ) = 3/100+17/100 by norm_num,Real.rpow_add ht,
    mul_right_comm] at he
  exact le_of_mul_le_mul_right he (by positivity)

theorem gain_small (N : ℕ) [NeZero N] (hu : 0 ≤ u) (hv : 0 ≤ v) :
    weightedGain N u v ≤ 2 * mesh N^(-103/50:ℝ) := by
  have hm := mesh_pos N
  have hm' := mesh_le N
  rw [weightedGain,length_sq N hu,length_sq N hv]
  refine (gain_mono (sq_pos_of_pos hm) (sq_pos_of_pos hm)
    (le_add_of_nonneg_left hu) (le_add_of_nonneg_left hv)).trans ?_
  rw [gain_min (sq_pos_of_pos hm) (sq_pos_of_pos hm),two_mul]
  refine add_le_add ((min_le_left ..).trans_eq ?_) ?_
  · rw [square_weight hm]
    norm_num
  rw [square_weight hm]
  exact Real.rpow_le_rpow_of_exponent_ge hm hm' (by norm_num)

theorem Prepared.second_early (h : Prepared Q f A)
    (ht : 0 < t) (ht' : t ≤ 1) (hm : t ≤ mesh N^2) :
    mesh N^(3/50:ℝ) * ‖secondFlow Q f t‖ ≤ 2 * A^2 := by
  have hp := mesh_pos N
  have hb (u : ℝ) (hu : u ∈ uIoc (0:ℝ) t) :
      ‖P N (t-u) (Q.eval (P N u f))‖ ≤ A^2 * (2 * mesh N^(-103/50:ℝ)) := by
    rw [uIoc_of_le ht.le] at hu
    have hv := sub_nonneg.mpr hu.2
    exact (h.quad _ ⟨hu.1.le,hu.2.trans ht'⟩ _ ⟨hv,(sub_le_self _ hu.1.le).trans ht'⟩).trans
      (mul_le_mul_of_nonneg_left (gain_small N hu.1.le hv) (sq_nonneg _))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero,abs_of_pos ht] at hi
  refine (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left hm (by positivity))) (Real.rpow_nonneg hp.le (3/50))).trans_eq ?_
  have he : mesh N^(3/50:ℝ)*mesh N^(-103/50:ℝ)*mesh N^2 = 1 := by
    rw [← Real.rpow_add hp,← Real.rpow_natCast,← Real.rpow_add hp]
    norm_num
  linear_combination 2 * A^2 * he

theorem Prepared.second_mesh (h : Prepared Q f A) (ht : 0 < t) (ht' : t ≤ 1) :
    mesh N^(3/50:ℝ) * ‖secondFlow Q f t‖ ≤ 750 * A^2 := by
  rcases le_total t (mesh N^2) with hm | hm
  · exact (h.second_early ht ht' hm).trans (by gcongr; norm_num)
  have hp := mesh_pos N
  have hh := h.second_now (step_axis 0) ht ht'
  have hr := Real.rpow_le_rpow (sq_nonneg _) hm (by norm_num : (0:ℝ) ≤ 3/100)
  rw [square_weight hp,show (2:ℝ)*(3/100)=3/50 by norm_num] at hr
  exact le_trans (mul_le_mul hr (le_add_of_nonneg_right (by positivity))
    (norm_nonneg _) (by positivity)) hh

theorem Prepared.second_bound (h : Prepared Q f A) (ha : step a)
    (ht : 0 < t) (ht' : t ≤ 1) : weighted a t (secondFlow Q f t) ≤ 1500 * A^2 := by
  exact (add_le_add (h.second_now ha ht ht') (h.second_mesh ht ht')).trans_eq (by ring)

end KS.SpatialFlow
