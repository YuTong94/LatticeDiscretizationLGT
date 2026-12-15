import KSRefinement.EnergyBox
import KSRefinement.Chart

/-!
# Directional rows and the actual Hessian paths
-/
noncomputable section
namespace KS.Decay
open Filter Finset Real Metric
open scoped Topology

variable {I Z E : Type} [Fintype I] [PseudoMetricSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : I → Z} {s : Set E} {η A L : ℝ} {U : E → Matrix I I ℝ}

/-- Take a directional derivative in the sum over a whole row. -/
theorem RowControl.velocity (h : RowControl p p s η A L U) {x v : E} (hx : s ∈ 𝓝 x)
    {W : Matrix I I ℝ}
    (hd : ∀ i j, HasDerivAt (fun t : ℝ => U (x + t • v) i j) (W i j) 0) :
    ExpRows p p η (L*‖v‖) W := by
  intro i
  have ht : Tendsto (fun t : ℝ => ∑ j, exp (η*dist (p i) (p j)) *
      |t⁻¹ • (U (x + t • v) i j - U x i j)|) (𝓝[>] 0)
      (𝓝 (∑ j, exp (η*dist (p i) (p j)) * |W i j|)) := by
    refine tendsto_finset_sum _ (fun j _ => tendsto_const_nhds.mul ?_)
    simpa only [zero_add,zero_smul,add_zero] using (hd i j).tendsto_slope_zero_right.abs
  have he : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => x + t • v)).tendsto 0
  refine le_of_tendsto ht ?_
  filter_upwards [((he.mono_left nhdsWithin_le_nhds) hx),self_mem_nhdsWithin] with t ht' hp
  have hp' : 0 < t := hp
  have hr := h.change x (mem_of_mem_nhds hx) (x + t • v) ht' i
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp'] at hr
  simp only [smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp',mul_left_comm _ t⁻¹,← mul_sum]
  exact (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hp'.le)).trans_eq
    (by field_simp; ring)

end KS.Decay

namespace KS.Flat
open Decay Metric Set

variable {I : Type} [Fintype I] [DecidableEq I] {f : (I → ℝ) → ℝ}
  {z v : I → ℝ} {θ U V d a : ℝ}

theorem hessian_entry (hf : ContDiffAt ℝ 3 f z) (i j : I) :
    DifferentiableAt ℝ (fun x => hessian f x i j) z := by
  have hh := (iterated_slope (n := 2) (f := f) (x := z) (by norm_num; exact hf) ![unit i,unit j]).1
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,Matrix.cons_val_one,hessian] using hh

omit [DecidableEq I] in
theorem within_twice (hz : ‖z‖ ≤ a) (hv : ‖v‖ ≤ a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖z + t • v‖ ≤ 2*a := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,two_mul]
  exact add_le_add hz ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv)

variable [PseudoMetricSpace I]

/-- A finite differentiability hypothesis at order three suffices. -/
def energySegment (hf : ∀ x, ‖x‖ ≤ d → ContDiffAt ℝ 3 f x)
    (h : RowControl id id (closedBall 0 d) θ U V (hessian f))
    (ha : 2*a < d) (hz : ‖z‖ ≤ a) (hv : ‖v‖ ≤ a) :
    Segment (fun t : ℝ => hessian f (z + t • v)) θ V a := by
  let W (t : ℝ) := Matrix.of (fun i j => fderiv ℝ (fun u => hessian f u i j) (z+t • v) v)
  have hb {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) := (within_twice hz hv ht).trans_lt ha
  have hd {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i j : I) :=
    (hessian_entry (hf _ (hb ht).le) i j).hasFDerivAt
  refine ⟨h.slope,W,?_,?_,?_⟩
  · intro t ht i j
    exact ((hd ht i j).comp_hasDerivAt t (by simpa using
      ((hasDerivAt_id' t).smul_const v).const_add z :
      HasDerivAt (fun s : ℝ => z + s • v) v t)).hasDerivWithinAt
  · intro t ht
    have hs := closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (hb ht))
    refine (h.velocity (v := v) (W := W t) hs ?_).mono (mul_le_mul_of_nonneg_left hv h.slope)
    intro i j
    have hl : HasDerivAt (fun s : ℝ => z+t • v + s • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (z+t • v)
    have he : HasFDerivAt (fun u => hessian f u i j)
        (fderiv ℝ (fun u => hessian f u i j) (z+t • v)) (z+t • v + (0:ℝ) • v) := by
      simpa using hd ht i j
    exact he.comp_hasDerivAt 0 hl
  intro t ht i j
  exact congrFun (congrFun (hessian_symm ((hf _ (hb ht).le).of_le (by exact_mod_cast Nat.le_succ 2))) j) i

end KS.Flat
