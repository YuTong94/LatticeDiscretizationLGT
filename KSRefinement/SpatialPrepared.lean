import KSRefinement.SpatialStencil

/-!
# Initial field estimates for the discrete nonlinear heat equation

The control of the linear heat flow includes its signed first differences.
The bound on quadratic forcing applies after a second heat evolution.
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Finset KS.Maximal
variable {I : Type} [Fintype I] {f : Data N}

variable {Q : Stencil N I}

theorem P_time {g : ℝ → Data N} {s : ℝ → ℝ} (hs : Continuous s) (hg : Continuous g) :
    Continuous (fun u => P N (s u) (g u)) := by
  have h : Continuous (heat N) :=
    continuous_iff_continuousAt.mpr fun t => (heat_deriv N t).continuousAt
  exact continuous_pi fun a => (h.comp hs).clm_apply ((continuous_apply a).comp hg)

theorem Stencil.Bound.quadraticData (h : Q.Bound f A) :
    Flow.QuadraticData (P N) (fun u => Q.eval (P N u f)) A where
  zero := P_zero
  add _ _ x := P_add x _ _
  bound hu hu' hv hv' := (h _ ⟨hu.le,hu'⟩ _ ⟨hv.le,hv'⟩).trans
    (mul_le_mul_of_nonneg_left (gain_at_mesh N hu hv) (sq_nonneg _))
  measurable _ _ :=
    (P_time (continuous_const.sub continuous_id) (Q.continuous.comp (P_cont f))).aestronglyMeasurable

structure Prepared (Q : Stencil N I) (f : Data N) (A : ℝ) : Prop where
  one : 1 ≤ A
  linear : ∀ a, Control (f a) (51/100) A
  quad : Q.Bound f A

theorem Prepared.nn (h : Prepared Q f A) : 0 ≤ A := zero_le_one.trans h.one

theorem Prepared.mono (h : Prepared Q f A) (hAB : A ≤ B) : Prepared Q f B := by
  refine ⟨h.one.trans hAB,fun a => (h.linear a).mono hAB,?_⟩
  intro u hu v hv
  exact (h.quad u hu v hv).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.nn hAB 2) (weightedGain_nn N hu.1 hv.1))

theorem Prepared.value_mesh (h : Prepared Q f A) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ‖P N u f‖ ≤ 2*A * (length N u ^ 2)^(-53/200:ℝ) := by
  have := h.nn
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a =>
    regular_value (h.linear a) le_rfl hu hu'

theorem Prepared.gradient_mesh (h : Prepared Q f A) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {a : Wilson.Vertex N} (ha : step a) :
    ‖D a (P N u f)‖ ≤ 2*A * (length N u ^ 2)^(-153/200:ℝ) := by
  have := h.nn
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b =>
    regular_gradient (h.linear b) le_rfl hu hu' ha

theorem Prepared.value (h : Prepared Q f A) (hu : 0 < u) (hu' : u ≤ 1) :
    ‖P N u f‖ ≤ 2*A * u^(-53/200:ℝ) :=
  (h.value_mesh hu.le hu').trans (mul_le_mul_of_nonneg_left
    (inverse_at_mesh N hu (by norm_num)) (mul_nonneg zero_le_two h.nn))

theorem Prepared.gradient (h : Prepared Q f A) (hu : 0 < u) (hu' : u ≤ 1)
    {a : Wilson.Vertex N} (ha : step a) :
    ‖D a (P N u f)‖ ≤ 2*A * u^(-153/200:ℝ) :=
  (h.gradient_mesh hu.le hu' ha).trans (mul_le_mul_of_nonneg_left
    (inverse_at_mesh N hu (by norm_num)) (mul_nonneg zero_le_two h.nn))

theorem heatDerivative {a : Wilson.Vertex N} (ha : step a) :
    Flow.HeatDerivative (P N) (D a) 3 := by
  intro v hv _ f
  have hh := gradient_bound ha hv.le f
  rw [mul_comm,← le_div_iff₀ (length_pos N hv.le),div_eq_mul_inv] at hh
  refine hh.trans ?_
  rw [mul_right_comm,Real.rpow_neg hv.le,← Real.sqrt_eq_rpow]
  have hl : Real.sqrt v ≤ length N v :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (mesh N)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos_of_pos hv) hl) (by norm_num))
    (norm_nonneg _)

end KS.SpatialFlow
