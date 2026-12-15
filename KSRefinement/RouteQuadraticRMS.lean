import KSRefinement.RouteQuadraticLog

/-!
# Uniform quadratic heat estimates in Section 8

A common constant controls the contribution at a single scale and
the whole field. The same logarithmic factor works at every even
moment order after multiplication by the order.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory Spatial Finset
variable {p q : Fin R.J} {C D : ℝ}

variable {r : Fin R.J} {U V H a b η : ℝ}

open SpatialHeat

theorem Moment.rms {f : R.Inputs → ℝ} (h : R.Moment f 1 C) :
    √(∫ ξ, f ξ ^ 2 ∂R.joint) ≤ C :=
  sqrt_le_iff.mpr ⟨h.1,h.2.2⟩

theorem shellLog_le (ha : 0 < a) (ha' : a ≤ 1) (hu : 0 < U) :
    shellLog a U ≤ 1 + max 0 (log (1/U)) :=
  add_le_add le_rfl (max_le_max le_rfl (log_le_log (div_pos ha hu)
    (div_le_div_of_nonneg_right ha' hu.le)))

theorem uniform_quadratic_moments (hA : A.Regular)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hr : 0 < ρ) (d b : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N T n : ℕ) [NeZero N] [NeZero T] (R : Route N T n S.k)
        (j : ℕ), j ≤ R.J →
      ∀ e : R.Readout j, ∀ v : List (R.Plane j), SpatialHeat.Steps v → v.length = d →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ (m : ℕ) (x : R.Plane j),
        let U := length (R.width j) u
        (∀ r : Fin R.J, j ≤ r.val →
          R.Moment (quadraticTest e (R.atScale hA ρ j r) v b u x) m
            (C * m / U^(d+2*b) * min 1 √(R.spacing r/U))) ∧
        R.Moment (quadraticTest e (R.quadraticField hA ρ j) v b u x) m
          (C * m / U^(d+2*b) * (1+max 0 (log (1/U)))) := by
  obtain ⟨h⟩ := kernels_exist hA hr
  let L := h.scaleMomentCost d b
  let C := max 1 (max L (L*logSeriesCost))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  have hL : L ≤ C := (le_max_left _ _).trans (le_max_right ..)
  have hD : L*logSeriesCost ≤ C := (le_max_right _ _).trans (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro N T n _ _ R j hj e v hl hd u hu ht m x U
  subst d
  have hU : 0 < U := length_pos _ hu
  constructor
  · intro r hr
    refine (h.scale_moment hc e hr hl b hu ht m x).mono ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg m)) (pow_pos hU _).le)
      (le_min zero_le_one (sqrt_nonneg _))
  refine (h.quadratic_log hc e hj hl b hu ht m x).mono ?_
  exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg m))
    (pow_pos hU _).le) (shellLog_le (R.spacing_pos _) (R.spacing_le_one _) hU)
    (shellLog_pos ..).le (by positivity)

theorem uniform_quadratic_rms (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hr : 0 < ρ) (d b : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N T n : ℕ) [NeZero N] [NeZero T] (R : Route N T n S.k) (j : ℕ), j ≤ R.J →
      ∀ e : R.Readout j, ∀ v : List (R.Plane j), SpatialHeat.Steps v → v.length = d →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ x : R.Plane j,
        let U := length (R.width j) u
        (∀ r : Fin R.J, j ≤ r.val →
          √(∫ ξ, quadraticTest e (R.atScale hA ρ j r) v b u x ξ ^ 2 ∂R.joint) ≤
            C / U^(d+2*b) * min 1 √(R.spacing r/U)) ∧
        √(∫ ξ, quadraticTest e (R.quadraticField hA ρ j) v b u x ξ ^ 2 ∂R.joint) ≤
          C / U^(d+2*b) * (1+max 0 (log (1/U))) := by
  obtain ⟨C,hC,h⟩ := uniform_quadratic_moments hA hc hr d b
  refine ⟨C,hC,?_⟩
  intro N T n _ _ R j hj e v hl hd u hu ht x
  have h₀ := h N T n R j hj e v hl hd u hu ht 1 x
  simp only [Nat.cast_one,mul_one] at h₀
  exact ⟨fun r hr => (h₀.1 r hr).rms,h₀.2.rms⟩

end KS.Tile.Route
