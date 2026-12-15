import KSRefinement.TangentTree

/-!
# The first nonzero coefficient of a rooted density

A curve of fine fields through zero needs only a first derivative.
After division by the corresponding power of the ray parameter, the
whole array converges by continuity of its weighted multilinear form.
-/
noncomputable section
namespace KS.Flat
open Cover Axial Rooted Stencil Filter Topology Real Asymptotics
open scoped Classical
set_option synthInstance.maxSize 1024
variable {N T k n : ℕ} [NeZero N] [NeZero T] {μ : ℝ} {z : Site} {x : Source N T k → ℝ}

theorem weightedColors_zero (z : Site) :
    weightedColors z (nonlinear (0 : Source N T k → ℝ)) = 0 := by
  have he := weightedColors_error (N := N) (T := T) (k := k) (x := 0)
    (by simpa using logRadius_pos) z
  simpa using he

theorem weightedColors_derivative (z : Site) :
    HasFDerivAt (fun x : Source N T k → ℝ => weightedColors z (nonlinear x))
      (treeDifferential z) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε he
  have hc : 0 < 1764*Axial.logCost := mul_pos (by norm_num) Axial.logCost_pos
  filter_upwards [Metric.ball_mem_nhds (0 : Source N T k → ℝ)
    (lt_min logRadius_pos (div_pos he hc))] with x hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hx)
  simp only [zero_add,weightedColors_zero,sub_zero]
  refine (weightedColors_error h₁ z).trans ?_
  rw [sq,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  rw [mul_comm]
  exact ((lt_div_iff₀ hc).mp h₂).le

theorem tree_tangent {f : ℝ → Source N T k → ℝ} {v : Source N T k → ℝ}
    (h₀ : f 0 = 0) (hd : HasDerivAt f v 0) (z : Site) :
    Tendsto (fun t : ℝ => t⁻¹ • weightedColors z (nonlinear (f t))) (𝓝[≠] 0)
      (𝓝 (treeDifferential z v)) := by
  have hh : HasFDerivAt (fun x => weightedColors z (nonlinear x)) (treeDifferential z)
      (f 0) := by rw [h₀]; exact weightedColors_derivative z
  simpa only [Function.comp_apply,zero_add,h₀,weightedColors_zero,sub_zero] using
    (hh.comp_hasDerivAt 0 hd).tendsto_slope_zero

def tangentDensity (hμ : 0 < μ) (a : Coeff Component n) (z : Site) (v : Source N T k → ℝ) :=
  form hμ 2 Cover.radius n a (fun _ => treeDifferential z v)

theorem density_tangent {f : ℝ → Source N T k → ℝ} {v : Source N T k → ℝ}
    (h₀ : f 0 = 0) (hd : HasDerivAt f v 0) (hμ : 0 < μ) (a : Coeff Component n) (z : Site) :
    Tendsto (fun t : ℝ => density μ a z (nonlinear (f t)) / t^n) (𝓝[≠] 0)
      (𝓝 (tangentDensity hμ a z v)) := by
  let F := form hμ 2 Cover.radius n a
  have he := tree_tangent h₀ hd z
  have hc : Continuous (fun x : LogField => Envelope.Form.diag F x) :=
    F.cont.comp (continuous_pi fun _ => continuous_id)
  refine (hc.continuousAt.tendsto.comp he).congr (fun t => ?_)
  rw [Function.comp_apply,Envelope.Form.scale,density_weighted hμ,inv_pow,
    div_eq_mul_inv,mul_comm]
  rfl

end KS.Flat
