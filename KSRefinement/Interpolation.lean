import KSRefinement.ResponseTV
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The two regular endpoints of the interpolation

The input is a family of unnormalized log densities on one fixed domain.
The probability measures, equivalence of their null sets and endpoint
distance follow from normalization and the absolute response estimate.
-/

noncomputable section
namespace KS.Response
open MeasureTheory Real Set

variable {Y : Type} [MeasurableSpace Y]

def law (μ : Measure Y) (G : Y → ℝ → ℝ) (z : ℝ → ℝ) (x : ℝ) : Measure Y :=
  μ.withDensity fun u => ENNReal.ofReal (exp (G u x - z x))

structure Interpolation (C a b : ℝ) (left right : Measure Y) where
  μ : Measure Y
  G : Y → ℝ → ℝ
  z : ℝ → ℝ
  D : ℝ
  M : ℝ
  E : ℝ
  c : ℝ → ℝ
  Φ : Y → ℝ → ℝ
  hm : 0 ≤ M
  he : 0 ≤ E
  slope : M ≤ C * ((a / b) ^ (1 / 8 : ℝ) / b ^ 4)
  error : E ≤ C * b ^ 493
  action : D ≤ C / a ^ 4
  total : Tilt z D
  fibers : ∀ᵐ u ∂μ, Tilt (G u) D
  integrable : ∀ x ∈ Icc (0:ℝ) 1, Integrable (fun u => exp (G u x)) μ
  partition : ∀ x ∈ Icc (0:ℝ) 1, exp (z x) = ∫ u, exp (G u x) ∂μ
  trial : ∀ᵐ u ∂μ, Approximation (G u) c (Φ u) M E
  start : law μ G z 0 = left
  finish : law μ G z 1 = right

namespace Interpolation
variable {C a b : ℝ} {left right : Measure Y} (I : Interpolation C a b left right)

abbrev ν := law I.μ I.G I.z

theorem density (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    Integrable (fun u => exp (I.G u x - I.z x)) I.μ := by
  simp only [exp_sub]
  exact (I.integrable x hx).div_const _

theorem mass (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (s : Set Y) (hs : MeasurableSet s) :
    I.ν x s = ENNReal.ofReal (∫ u in s, exp (I.G u x - I.z x) ∂I.μ) := by
  rw [ν, law, withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal (I.density x hx).integrableOn
    (ae_of_all _ fun _ => (exp_pos _).le)).symm

theorem prob (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (I.ν x) := by
  constructor
  rw [I.mass x hx _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [exp_sub, integral_div, ← I.partition x hx, div_self (exp_pos _).ne', ENNReal.ofReal_one]

theorem equivalent (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : I.ν x ≪ I.μ ∧ I.μ ≪ I.ν x :=
  ⟨withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' (I.density x hx).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')⟩

include I in
theorem tv {s : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (ha₁ : a ≤ 1/2) (hs : 1 ≤ s)
    (hl : a ^ (1 / 64 : ℝ) / s ≤ b) (hu : b ≤ a ^ (1 / 64 : ℝ)) :
    Comparison.tv left right ≤ 7 * (C*s^5) * a^(31/512:ℝ) := by
  have h := q1 ha ha₁ hs hl hu hC I.slope I.error I.action I.hm I.he I.total I.fibers
    (ν := I.ν) (fun x hx => (I.prob x hx).ne_zero) I.equivalent I.integrable I.partition I.trial
  have he (x) (hx : x ∈ Icc (0:ℝ) 1) (S : Set Y) (hS : MeasurableSet S) :
      (I.ν x).real S = ∫ u in S, exp (I.G u x - I.z x) ∂I.μ := by
    rw [Measure.real, I.mass x hx S hS, ENNReal.toReal_ofReal (integral_nonneg fun _ => (exp_pos _).le)]
  refine (congrArg₂ Comparison.tv I.start.symm I.finish.symm).le.trans ?_
  exact (tv_from_response I.total I.fibers I.prob I.equivalent I.density he).trans
    (by linarith only [h])

end Interpolation
end KS.Response
