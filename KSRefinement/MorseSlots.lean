import KSRefinement.MorseData

/-!
# The differentiation index of the square root

The three Hessian indices are interchangeable before applying the
Sylvester inverse. We carry simultaneous exponential weights in two
distances through that inverse. One pays for contraction against the
displacement and the other for summation over derivative directions.
-/
noncomputable section
namespace KS.Flat
open Decay Metric Filter Topology Real Finset
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {x v : I → ℝ} {f : (I → ℝ) → ℝ} {a η U D ρ G W V : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem slot_increment [PseudoMetricSpace I] (hr : 0 ≤ ρ) (k : I) (p q : I × I) :
    ρ*dist p.1 p.2 + 2*ρ*dist p.1 k ≤
      4*ρ*dist p q + (ρ*dist q.1 q.2 + 2*ρ*dist q.1 k) := by
  have hp := pair_increment hr p q
  have hh : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left ..
  have ht : dist p.1 k ≤ dist p q + dist q.1 k := by linarith [dist_triangle p.1 q.1 k]
  nlinarith

variable [PseudoMetricSpace I]
namespace MorseData
variable (h : MorseData f x a η U D ρ G W V)
include h

theorem average_symm {z : I → ℝ} (hz : ‖z‖ ≤ a) :
    (morseMatrix f x z)ᵀ = morseMatrix f x z := by
  rw [← h.square z hz,Matrix.transpose_mul,transpose_posDef (h.roots z hz).pos]

theorem velocity_symm (hv : ‖v‖ < a) (u : I → ℝ) (i j : I) :
    matrixVelocity (morseMatrix f x) v u i j = matrixVelocity (morseMatrix f x) v u j i := by
  have he : (fun z => morseMatrix f x z i j) =ᶠ[𝓝 v] (fun z => morseMatrix f x z j i) := by
    filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hv)] with z hz
    exact congrArg (fun M => M j i) (h.average_symm (mem_closedBall_zero_iff.mp hz))
  have hd := ((morse_smooth h.smooth h.center hv 1).differentiableAt (by simp)).hasFDerivAt
  have ha := hasFDerivAt_pi'.mp hd (i,j)
  have hb := hasFDerivAt_pi'.mp hd (j,i)
  exact DFunLike.congr_fun (ha.unique (hb.congr_of_eventuallyEq he)) u

theorem velocity_slot (hv : ‖v‖ < a) (i j k : I) :
    matrixVelocity (morseMatrix f x) v (unit k) i j =
      matrixVelocity (morseMatrix f x) v (unit j) k i := by
  rw [h.velocity_symm hv]
  exact morse_slot h.smooth h.center hv j i k

theorem slot_bound (hv : ‖v‖ < a) (i j k : I) :
    exp (ρ*dist i j + 2*ρ*dist i k) *
      |matrixVelocity (morseMatrix f x) v (unit k) i j| ≤ V := by
  have hr := h.control.rate
  have he := h.control.le
  have hb (l : I) := h.average_velocity hv (unit l)
  simp only [unit_norm,mul_one] at hb
  rcases le_total (dist i k) (dist i j) with hd|hd
  · refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (abs_nonneg _))
      ((hb k).entry i j)
    have ht : 3*ρ ≤ η := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ht (dist_nonneg (x := i) (y := j))]
  · rw [h.velocity_slot hv]
    refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (abs_nonneg _))
      ((hb j).entry k i)
    rw [dist_comm k i]
    have ht : 3*ρ ≤ η := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ht (dist_nonneg (x := i) (y := k))]

theorem derivative_slot (hv : ‖v‖ < a) (i j k : I) :
    exp (ρ*dist i j + 2*ρ*dist i k) *
      |matrixVelocity (morseRoot f x) v (unit k) i j| ≤ W*V := by
  have hr := h.roots v hv.le
  have ha := h.control.inverse _ _ hr hr
  have ht := ha.envelope (F := fun p => ρ*dist p.1 p.2 + 2*ρ*dist p.1 k)
    (x := entries (matrixVelocity (morseMatrix f x) v (unit k)))
    h.slope (slot_increment h.control.rate.le k) (fun p => h.slot_bound hv p.1 p.2 k) (i,j)
  rw [← h.control.solve hr hr (h.root_derivative hv (unit k))] at ht
  exact ht

end MorseData
end KS.Flat
