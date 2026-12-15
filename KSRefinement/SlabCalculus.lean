import KSRefinement.SlabDelta

/-!
# Calculus on the spatial links of a single slab

The derivatives are along the same left translations that define
the physical Hamiltonian. We use real functions for the logarithm.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

def diff (e : Link N) (j : Fin 3) (f : Config N → ℝ) (U : Config N) :=
  deriv (fun z => f (turn e j z U)) 0

def lap (f : Config N → ℝ) (U : Config N) :=
  ∑ e : Link N, ∑ j, diff e j (diff e j f) U

def pairing (f g : Config N → ℝ) (U : Config N) :=
  ∑ e : Link N, ∑ j, diff e j f U * diff e j g U

def operator (G a : ℝ) (f : Config N → ℝ) (U : Config N) :=
  -(G/2) * lap f U + potential G a U * f U

structure Regular (f : Config N → ℝ) : Prop where
  cont : Continuous f
  first : ∀ e j, Continuous (diff e j f)
  second : ∀ e j, Continuous (diff e j (diff e j f))
  exists₁ : ∀ e j U, DifferentiableAt ℝ (fun z => f (turn e j z U)) 0
  exists₂ : ∀ e j U, DifferentiableAt ℝ (fun z => diff e j f (turn e j z U)) 0

namespace Regular
omit [NeZero N]
variable (h : Regular f)
include h

theorem at_zero (e : Link N) (j : Fin 3) (U : Config N) :
    HasDerivAt (fun z => f (turn e j z U)) (diff e j f U) 0 := (h.exists₁ e j U).hasDerivAt

theorem twice (e : Link N) (j : Fin 3) (U : Config N) :
    HasDerivAt (fun z => diff e j f (turn e j z U)) (diff e j (diff e j f) U) 0 :=
  (h.exists₂ e j U).hasDerivAt

theorem diff_mul (k : Regular g) (e : Link N) (j : Fin 3) :
    diff e j (f*g) = diff e j f * g + f * diff e j g := by
  funext U
  have he := ((h.at_zero e j U).mul (k.at_zero e j U)).deriv
  rw [turn_zero] at he
  exact he

theorem twice_mul (k : Regular g) (e : Link N) (j : Fin 3) (U : Config N) :
    diff e j (diff e j (f*g)) U =
      diff e j (diff e j f) U * g U + f U * diff e j (diff e j g) U +
        2 * (diff e j f U * diff e j g U) := by
  rw [h.diff_mul k]
  have he := (((h.twice e j U).mul (k.at_zero e j U)).add
    ((h.at_zero e j U).mul (k.twice e j U))).deriv
  rw [turn_zero] at he
  refine he.trans ?_
  ring

theorem mul (k : Regular g) : Regular (f*g) := by
  refine ⟨h.cont.mul k.cont,fun e j => ?_,fun e j => ?_,fun e j U =>
    (h.exists₁ e j U).mul (k.exists₁ e j U),fun e j U => ?_⟩
  · rw [h.diff_mul k]
    exact ((h.first e j).mul k.cont).add (h.cont.mul (k.first e j))
  · rw [funext (h.twice_mul k e j)]
    exact (((h.second e j).mul k.cont).add (h.cont.mul (k.second e j))).add
      (continuous_const.mul ((h.first e j).mul (k.first e j)))
  rw [h.diff_mul k]
  exact ((h.exists₂ e j U).mul (k.exists₁ e j U)).add
    ((h.exists₁ e j U).mul (k.exists₂ e j U))

theorem diff_exp (e : Link N) (j : Fin 3) (U : Config N) :
    diff e j (fun V => Real.exp (f V)) U = Real.exp (f U) * diff e j f U := by
  have he := (h.at_zero e j U).exp.deriv
  rw [turn_zero] at he
  exact he

theorem twice_exp (e : Link N) (j : Fin 3) (U : Config N) :
    diff e j (diff e j (fun V => Real.exp (f V))) U =
      Real.exp (f U) * (diff e j (diff e j f) U + diff e j f U * diff e j f U) := by
  rw [funext (h.diff_exp e j)]
  have he := ((h.at_zero e j U).exp.mul (h.twice e j U)).deriv
  rw [turn_zero] at he
  refine he.trans ?_
  ring

theorem exp : Regular (fun V => Real.exp (f V)) := by
  refine ⟨h.cont.rexp,fun e j => ?_,fun e j => ?_,fun e j U =>
    (h.exists₁ e j U).exp,fun e j U => ?_⟩
  · rw [funext (h.diff_exp e j)]
    exact h.cont.rexp.mul (h.first e j)
  · rw [funext (h.twice_exp e j)]
    exact h.cont.rexp.mul ((h.second e j).add ((h.first e j).mul (h.first e j)))
  rw [funext (h.diff_exp e j)]
  exact (h.exists₁ e j U).exp.mul (h.exists₂ e j U)

end Regular

theorem Regular.lap_mul (h : Regular f) (k : Regular g) (U : Config N) :
    lap (f*g) U = lap f U * g U + f U * lap g U + 2 * pairing f g U := by
  simp only [lap,pairing,h.twice_mul k,sum_add_distrib,sum_mul,mul_sum]

theorem Regular.lap_exp (h : Regular f) (U : Config N) :
    lap (fun V => Real.exp (f V)) U = Real.exp (f U) * (lap f U + pairing f f U) := by
  simp only [lap,pairing,h.twice_exp,sum_add_distrib,← mul_sum]

end KS.Microscopic
