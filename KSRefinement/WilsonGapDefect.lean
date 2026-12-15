import KSRefinement.WilsonGapEquation

/-!
# Integrated defects in the weighted gap norm
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Finset Smooth Set
variable {M m : ℕ} [NeZero M] {f : Data N} {a : Vertex N} {b : Vertex M} {A B E K t τ : ℝ}
open Real
variable {Y : ℝ → Data N} {δ u : ℝ}
variable {Z : ℝ → Data M} {g : Data M} {s : ℝ}
namespace Restart
variable (h : Restart f g Y Z m K τ δ)
include h

theorem later (ht : t ∈ Icc δ τ) (hu : u ∈ Ioo 0 (t-δ)) :
    u+δ ∈ Ioc 0 τ := by
  have hh := restart_maps δ t (Ioo_subset_Icc_self hu)
  exact ⟨h.pos.trans_le hh.1,hh.2.trans ht.2⟩

theorem source_bound (ht : t ∈ Icc δ τ) (hu : u ∈ Ioo 0 (t-δ)) :
    Slope (source Y δ u) (K^9*δ^(-153/100:ℝ)) := by
  have hk := h.scale.pos
  exact (h.fine.source_gradient (h.later ht hu)).mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos h.pos (le_add_of_nonneg_left hu.1.le) (by norm_num))
    (by positivity))

theorem defect_bound (ht : t ∈ Icc δ τ) (hu : u ∈ Ioo 0 (t-δ)) :
    ‖defect M m Y δ u‖ ≤ K^10*δ^(17/100:ℝ) := by
  have hk := h.scale.pos
  have hm := mesh_pos M
  have hv := h.mesh_le_time.trans (le_add_of_nonneg_left hu.1.le)
  refine (h.fine.defect h.aligned (h.later ht hu) hv).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos h.pos (le_add_of_nonneg_left hu.1.le) (by norm_num))
    hm.le).trans (h.absorb (by norm_num))) (by positivity)

theorem defect_integral (hb : step b) (ht : t ∈ Ioc δ τ) :
    weightedGap b δ t (Flow.picard (P M) (defect M m Y δ) (t-δ)) ≤
      7*K^10*δ^(17/100:ℝ) := by
  have hp := h.pos
  have hk := h.scale.pos
  have hh := Ioc_subset_Icc_self ht
  have hr := (sub_le_self t hp.le).trans (ht.2.trans h.unit)
  refine (weightedGap_le _ hh h.unit hp.le _).trans
    ((picard_para (sub_pos.mpr ht.1) hr (h.defect_cont hh) (fun _ => h.defect_bound hh) hb).trans ?_)
  rw [← mul_assoc (7:ℝ)]
  exact mul_le_of_le_one_right (by positivity) hr

theorem integral_comm (hb : step b) (ht : t ∈ Ioc δ τ) :
    weightedGap b δ t (convError M m (source Y δ) (t-δ)) ≤
      49*K^10*δ^(17/100:ℝ) := by
  have hp := h.pos
  have hk := h.scale.pos
  have hm := mesh_pos M
  have hc := comparisonCost_pos
  have hh := Ioc_subset_Icc_self ht
  have hr := (sub_le_self t hp.le).trans (ht.2.trans h.unit)
  refine (weightedGap_le _ hh h.unit hp.le _).trans
    ((convError_bound h.aligned (sub_pos.mpr ht.1) hr (h.fine_source hh)
      (fun _ => h.source_bound hh) hb).trans ?_)
  refine (mul_le_of_le_one_right (by positivity) hr).trans ?_
  calc
    _ = 49*(comparisonCost*K^9)*(mesh M*δ^(-153/100:ℝ)) := by ring
    _ ≤ 49*(K*K^9)*δ^(17/100:ℝ) := mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h.heat_cost (by positivity)) (by norm_num))
        (h.absorb (by norm_num)) (by positivity) (by positivity)
    _ = _ := by ring

theorem linear_estimate (hb : step b) (ht : t ∈ Ioc δ τ) :
    weightedGap b δ t (linearError M m Y δ t) ≤ 74*K^10*δ^(17/100:ℝ) := by
  have hp := h.pos
  have hk := h.scale.pos
  refine (weightedGap_add _ h.pos.le ht.1.le _ _).trans ((add_le_add
    (h.heat_error hb (Ioc_subset_Icc_self ht) (h.fine.gradient h.start) (by norm_num))
    (h.integral_comm hb ht)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by
    norm_num
    linarith only [pow_le_pow_right₀ h.scale.one (by norm_num : 3 ≤ 10)]) (by positivity)

end Restart
end KS.SpatialFlow.Local
