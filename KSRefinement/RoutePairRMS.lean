import KSRefinement.RoutePairHeat

/-!
# Root mean square of a single ordered shell pair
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


open SpatialHeat
variable {r : Fin R.J} {e : R.Readout j} {u : ℝ} {v : List (R.Plane j)}

namespace Kernels
variable (h : Kernels hA k ρ)

theorem pair_rms (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hj : j ≤ r.val) (hp : r ≤ p) (q : Fin R.J) (he : e.OnSite)
    (hl : SpatialHeat.Steps v) (b : ℕ) (hu : 0 ≤ u) (ht : u ≤ 1) (x : R.Plane j) :
    let U := length (R.width j) u
    √(∫ ξ, pairHeat hA ρ r p q e v b u x ξ ^ 2 ∂R.joint) ≤
      √(h.pairedVarianceCost v.length b) / U^(v.length+2*b) *
        (R.spacing r / √(R.spacing p * R.spacing q)) * min 1 (R.spacing p/U) := by
  intro U
  have hU : 0 < U := length_pos _ hu
  have hr := R.spacing_pos r
  have hP := R.spacing_pos p
  have hQ := R.spacing_pos q
  have hC := h.pairedVarianceCost_nonneg v.length b
  have hh := h.pairHeat_decay hj hp q he he hl b hu ht x x
  dsimp only at hh
  rw [jointCovariance,pairHeat_centered hA hc,zero_mul,sub_zero,
    SpatialHeat.profile,SpatialHeat.separation,cells_self,mul_zero,mul_zero,zero_div,
    exp_zero,mul_one] at hh
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  simp_rw [sq (pairHeat hA ρ r p q e v b u x _)]
  refine ((le_abs_self _).trans hh).trans_eq ?_
  rw [mul_pow,mul_pow,div_pow,div_pow,sq_sqrt hC,sq_sqrt (mul_pos hP hQ).le,
    mul_comm 2 (v.length+2*b),pow_mul]
  unfold U
  ring

end Kernels

/-- Uniform in the output mesh, all three shells and the readout. -/
theorem uniform_pair_rms (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hr : 0 < ρ) (d b : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N T n : ℕ) [NeZero N] [NeZero T] (R : Route N T n S.k)
        (j : ℕ) (r p q : Fin R.J), j ≤ r.val → r ≤ p →
      ∀ e : R.Readout j, e.OnSite → ∀ l : List (R.Plane j), SpatialHeat.Steps l → l.length = d →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ x : R.Plane j,
        let U := length (R.width j) u
        √(∫ ξ, pairHeat hA ρ r p q e l b u x ξ ^ 2 ∂R.joint) ≤
          C / U^(d+2*b) * (R.spacing r / √(R.spacing p * R.spacing q)) *
            min 1 (R.spacing p/U) := by
  obtain ⟨h⟩ := kernels_exist hA hr
  refine ⟨max 1 √(h.pairedVarianceCost d b),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro N T n _ _ R j r p q hj hp e he l hl hd u hu ht x U
  subst d
  have hU : 0 < U := length_pos _ hu
  have hR := R.spacing_pos r
  have hP := R.spacing_pos p
  exact (h.pair_rms hc hj hp q he hl b hu ht x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))
      (by positivity)) (by positivity))

end KS.Tile.Route
