import KSRefinement.MorseRows

/-!
# A single smooth positive root on the Morse ball

The estimates in this file hold on the whole open displacement ball.
Only the inverse of the nonlinear coordinate map will require shrinking it.
-/
noncomputable section
namespace KS.Flat
open Decay Metric Filter Topology
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {x v : I → ℝ} {f : (I → ℝ) → ℝ} {a η U D ρ G W V C : ℝ}

def morseRoot (f : (I → ℝ) → ℝ) (x v : I → ℝ) :=
  positiveRoot (morseMatrix f x v)

def morseMap (f : (I → ℝ) → ℝ) (x v : I → ℝ) := morseRoot f x v *ᵥ v

def matrixVelocity (A : (I → ℝ) → Matrix I I ℝ) (v u : I → ℝ) :=
  assemble (fderiv ℝ (entries ∘ A) v u)

omit [DecidableEq I] in
theorem matrixVelocity_rows {A : (I → ℝ) → Matrix I I ℝ} [PseudoMetricSpace I]
    (h : RowControl id id (closedBall 0 a) η C V A)
    (hd : DifferentiableAt ℝ (entries ∘ A) v) (hv : ‖v‖ < a) (u : I → ℝ) :
    Rows η (V*‖u‖) (matrixVelocity A v u) := by
  refine h.velocity (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hv)) ?_
  intro i j
  have he := hasFDerivAt_pi'.mp hd.hasFDerivAt (i,j)
  have hl : HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add v
  rw [show v = v+(0:ℝ) • u by simp] at he
  simpa only [zero_smul,add_zero,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using! he.comp_hasDerivAt 0 hl

variable [PseudoMetricSpace I]

structure MorseData (f : (I → ℝ) → ℝ) (x : I → ℝ) (a η U D ρ G W V : ℝ) : Prop where
  radius : 0 < a
  center : ‖x‖ ≤ a
  control : RootControl I η U D ρ G W
  smooth : ∀ y, ‖y‖ ≤ 2*a → ∀ n : ℕ, ContDiffAt ℝ n f y
  variation : ∃ C, RowControl id id (closedBall 0 a) η C V (morseMatrix f x)
  roots : ∀ v, ‖v‖ ≤ a → RootBound η U D (morseRoot f x v)
  square : ∀ v, ‖v‖ ≤ a → morseRoot f x v * morseRoot f x v = morseMatrix f x v
  energy : ∀ v, ‖v‖ ≤ a → f (x+v)-f x = mass (morseMap f x v)/2

namespace MorseData
variable (h : MorseData f x a η U D ρ G W V)
include h

theorem slope : 0 ≤ V := h.variation.choose_spec.slope

theorem root_smooth (hv : ‖v‖ < a) (n : ℕ) :
    ContDiffAt ℝ n (entries ∘ morseRoot f x) v := by
  refine h.control.smooth ?_ ?_ (morse_smooth h.smooth h.center hv) n
  · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hv)] with u hu
    exact h.roots u (mem_closedBall_zero_iff.mp hu)
  · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hv)] with u hu
    exact h.square u (mem_closedBall_zero_iff.mp hu)

theorem root_derivative (hv : ‖v‖ < a) (u : I → ℝ) :
    sylvester (morseRoot f x v) (morseRoot f x v) *ᵥ entries (matrixVelocity (morseRoot f x) v u) =
      entries (matrixVelocity (morseMatrix f x) v u) := by
  refine h.control.derivative (S := morseRoot f x) ?_ ?_ (morse_smooth h.smooth h.center hv) u
  · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hv)] with z hz
    exact h.roots z (mem_closedBall_zero_iff.mp hz)
  · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hv)] with z hz
    exact h.square z (mem_closedBall_zero_iff.mp hz)

theorem root_rows {z : I → ℝ} (hv : ‖v‖ ≤ a) (hz : ‖z‖ ≤ a) :
    Rows ρ (G*(W*(V*‖v-z‖))) (morseRoot f x v - morseRoot f x z) := by
  refine h.control.difference (h.roots v hv) (h.roots z hz)
    (mul_nonneg h.slope (norm_nonneg _)) ?_
  rw [h.square v hv,h.square z hz]
  exact h.variation.choose_spec.change _ (mem_closedBall_zero_iff.mpr hz) _
    (mem_closedBall_zero_iff.mpr hv)

theorem average_velocity (hv : ‖v‖ < a) (u : I → ℝ) :
    Rows η (V*‖u‖) (matrixVelocity (morseMatrix f x) v u) :=
  matrixVelocity_rows h.variation.choose_spec
    ((morse_smooth h.smooth h.center hv 1).differentiableAt (by simp)) hv u

theorem derivative_rows (hv : ‖v‖ < a) (u : I → ℝ) :
    Rows ρ (G*(W*(V*‖u‖))) (matrixVelocity (morseRoot f x) v u) :=
  h.control.transfer (h.roots v hv.le) (h.roots v hv.le)
    (h.root_derivative hv u) (mul_nonneg h.slope (norm_nonneg _)) (h.average_velocity hv u)

end MorseData
end KS.Flat
