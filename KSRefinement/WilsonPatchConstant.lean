import KSRefinement.WilsonLinearization
import KSRefinement.PolarHessian
import KSRefinement.TaylorBall

/-!
# No quadratic Wilson response to spatially constant arrays

For a constant array the divergence is exactly zero. The plaquette
is a commutator, so its flux vanishes to first order. Transporting
the flux and subtracting it yields a term of order higher than two.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable (a b : Arm) (i : Fin 2) (o : Component) (p : Patch)
open Smooth Filter Topology
abbrev Vector := Component → ℝ
variable (z : Vector)

def flat (z : Vector) : Patch := fun s => z (channel s)

theorem flat_at : atLink a b i (flat z) = (fun c => z (i,c)) := rfl

theorem flat_div : div a (flat z) = 0 := by
  simp only [div,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,flat_at,sub_self,
    add_zero]

theorem flat_curl : dCurl b (flat z) = 0 := by
  rw [dCurl,flat_at,flat_at,flat_at,flat_at,add_comm,sub_self]

theorem flat_total : dTotal i (flat z) = 0 := by
  simp [dTotal,dSpeed,flat_curl,flat_div]

theorem flat_flux (t : ℝ) : curl b (t • flat z) = curl none (t • flat z) := by
  simp only [curl,link,map_smul,flat_at]

private theorem slope {f : ℝ → Quat} {v : Quat} (h : HasDerivAt f v 0) :
    Tendsto (fun t => t⁻¹ • (f t - f 0)) (𝓝[≠] 0) (𝓝 v) := by
  simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp h

private theorem transport_limit {f g : ℝ → Quat} {v : Quat} (hf : HasDerivAt f v 0)
    (hg : HasDerivAt g 0 0) (hf₀ : f 0 = 1) (hg₀ : g 0 = 0) :
    Tendsto (fun t => (t^2)⁻¹ • (star (f t) * g t * f t - g t)) (𝓝[≠] 0) (𝓝 0) := by
  have hu := slope hf
  have hw := slope hg
  simp only [hf₀] at hu
  simp only [hg₀,sub_zero] at hw
  have hc := (hf.continuousAt.tendsto.mono_left
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have h := (((hu.star.mul hw).mul hc).add (hw.mul hu))
  rw [mul_zero,zero_mul,zero_mul,add_zero] at h
  refine h.congr fun t => ?_
  rw [Quaternion.star_smul,star_sub,star_one,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← smul_add,← smul_add,smul_smul,
    ← sq,inv_pow]
  simp only [sub_mul,one_mul,mul_sub,mul_one]
  congr 1
  abel

theorem flat_prev :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • (prev i (t • flat z) - curl none (t • flat z)))
      (𝓝[≠] 0) (𝓝 0) := by
  have hg := curl_ray none (flat z)
  rw [flat_curl,map_zero] at hg
  simp only [prev,flat_flux]
  exact transport_limit (link_ray none (some i) i (flat z)) hg
    (by rw [zero_smul,link_zero]) (by rw [zero_smul,curl_zero])

theorem flat_speed :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • speed i (t • flat z)) (𝓝[≠] 0) (𝓝 0) := by
  by_cases h : i = 0
  · simp only [speed,if_pos h]
    exact flat_prev 1 z
  simpa only [speed,if_neg h,← smul_neg,neg_sub,neg_zero] using (flat_prev 0 z).neg

theorem flat_law :
    Tendsto (fun t : ℝ => law o (t • flat z) / t^2) (𝓝[≠] 0) (𝓝 0) := by
  have hu := (link_ray none none o.1 (flat z)).continuousAt.tendsto.mono_left
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hf := ((Axial.component_smooth o.2 1).continuous_fderiv (by simp)).continuousAt.tendsto
    (x := link none none o.1 ((0:ℝ) • flat z))
  have ha : Continuous (fun w : (Quat →L[ℝ] ℝ) × Quat => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have hh := (ha.tendsto _).comp ((hf.comp hu).prodMk_nhds ((flat_speed o.1 z).mul hu))
  simp only [Function.comp_apply] at hh
  rw [zero_mul,map_zero] at hh
  refine hh.congr fun t => ?_
  simp only [Function.comp_apply,law,total,map_smul,flat_div,map_zero,smul_zero,add_zero,
    mul_zero,sub_zero,smul_mul_assoc,smul_eq_mul,div_eq_inv_mul]

theorem flat_second : secondTerm (law o) (flat z) = 0 := by
  have hf : ContDiffAt ℝ 2 (law o) 0 := (law_smooth 2 o).contDiffAt
  obtain ⟨hc,hd,hdd⟩ := line_derivatives hf (flat z)
  rw [law_first,flat_total,Pi.zero_apply] at hd
  have hh := peano_two hc (by rw [zero_smul,law_zero]) hd
  rw [hdd,div_eq_inv_mul] at hh
  exact tendsto_nhds_unique hh (flat_law o z)

end KS.SpatialFlow.Local
