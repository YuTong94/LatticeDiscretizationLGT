import KSRefinement.SpatialBootstrapNorm

/-!
# Constant forcing bounds and first differences of Duhamel's formula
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

theorem D_laplace (a : Vertex N) (f : Data N) : D a (Δ N f) = Δ N (D a f) := by
  funext i
  have h : invariant (laplace N) := move_laplace
  exact congrArg (fun L : Op N => L (f i)) (h.diff_comm a).eq

theorem Forced.difference (h : Forced Y q s) (a : Vertex N) :
    Forced (fun t => D a (Y t)) (fun t => D a (q t)) s := by
  refine ⟨(D a).continuous.comp_continuousOn h.forcing,fun u hu => ?_⟩
  have hd := (D a).hasFDerivAt.comp_hasDerivWithinAt u (h.ode _ hu)
  rw [map_add,D_laplace] at hd
  exact hd

theorem integral_sqrt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {z : ℝ → F} (ht : 0 < t) (hz : ∀ u ∈ Ioo 0 t, ‖z u‖ ≤ A * (t-u)^(-(1/2):ℝ)) :
    ‖∫ u in (0:ℝ)..t, z u‖ ≤ 2*A*t^(1/2:ℝ) := by
  have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) z t
  rw [sub_self,sub_zero] at hh
  rw [← hh]
  have hb (u : ℝ) (hu : u ∈ Ioo 0 t) : ‖z (t-u)‖ ≤ A*u^(-(1/2):ℝ) := by
    simpa only [sub_sub_cancel] using hz (t-u) ⟨sub_pos.mpr hu.2,sub_lt_self t hu.1⟩
  refine (Flow.integral_le_power ht (by norm_num : (-1:ℝ) < -(1/2)) hb).trans_eq ?_
  rw [show -(1/2:ℝ)+1=1/2 by norm_num]
  ring

theorem integral_constant {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {z : ℝ → F} (ht : 0 < t) (hz : ∀ u ∈ Ioo 0 t, ‖z u‖ ≤ A) :
    ‖∫ u in (0:ℝ)..t, z u‖ ≤ A*t := by
  have he := Flow.integral_le_power (f := z) (A := A) ht (a := 0) (by norm_num)
    (fun u hu => by rw [Real.rpow_zero,mul_one]; exact hz u hu)
  simpa using he

theorem picard_grad (ht : 0 < t) (ht' : t ≤ 1) (hc : ContinuousOn q (Icc 0 t))
    (hq : ∀ u ∈ Ioo 0 t, ‖q u‖ ≤ A) (ha : step a) :
    ‖D a (Flow.picard (P N) q t)‖ ≤ 6*A*t^(1/2:ℝ) := by
  rw [Flow.picard,← (D a).intervalIntegral_comp_comm (conv_integrable hc ht.le)]
  refine (integral_sqrt (A := 3*A) ht ?_).trans_eq (by ring)
  intro u hu
  have hh := sub_pos.mpr hu.2
  refine (heatDerivative ha hh ((sub_le_self t hu.1.le).trans ht') _).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hq u hu) (by norm_num)) (by positivity)

theorem picard_para (ht : 0 < t) (ht' : t ≤ 1) (hc : ContinuousOn q (Icc 0 t))
    (hq : ∀ u ∈ Ioo 0 t, ‖q u‖ ≤ A) (ha : step a) :
    para a t (Flow.picard (P N) q t) ≤ 7*A*t := by
  have hh : ‖Flow.picard (P N) q t‖ ≤ A*t :=
    integral_constant ht fun u hu => (P_contract (sub_nonneg.mpr hu.2.le) _).trans (hq u hu)
  refine (add_le_add hh (mul_le_mul_of_nonneg_left (picard_grad ht ht' hc hq ha)
    (Real.rpow_nonneg ht.le (1/2)))).trans_eq ?_
  rw [mul_left_comm (t^(1/2:ℝ)),← Real.rpow_add ht,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  ring

theorem para_heat (ht : 0 < t) (ht' : t ≤ 1) (ha : step a) (f : Data N) :
    para a t (P N t f) ≤ 4 * ‖f‖ := by
  refine (add_le_add (P_contract ht.le _) (mul_le_mul_of_nonneg_left
    (heatDerivative ha ht ht' _) (Real.rpow_nonneg ht.le (1/2)))).trans_eq ?_
  rw [← mul_assoc, mul_left_comm _ (3:ℝ),← Real.rpow_add ht,add_neg_cancel,
    Real.rpow_zero]
  ring

theorem half_power (ht : 0 < t) {p : ℝ} (hp : -2 ≤ p) :
    (t/2)^p ≤ 4*t^p := by
  rw [div_eq_inv_mul,Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)⁻¹) ht.le,
    Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show -p ≤ 2 by linarith)).trans_eq ?_
  norm_num

end KS.SpatialFlow
