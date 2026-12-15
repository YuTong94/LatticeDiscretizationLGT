import KSRefinement.RouteBand
import KSRefinement.RouteResidual

/-!
# Exact comparison with a reconstruction stopped at any coarser level

The two observed meshes can use the same coarse portion, including
all nonlinear effects already present in the physical connection.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
variable {u : R.Fields}

def residualBand (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j l : ℕ)
    (u : R.Fields) (x : R.Inputs) :=
  ∑ r ∈ R.band j l, R.propagate S j r (R.defect hA ρ u x r)

theorem split_field (hA : A.Regular) (ρ : ℝ) (hj : j ≤ l) (hl : l ≤ R.J)
    (u : R.Fields) (x : R.Inputs) :
    u j = R.propagate S j l (u l) + R.linearBand hA ρ j l x +
      R.pairBand hA ρ j l x x + R.residualBand hA ρ j l u x := by
  have he := duhamel hA ρ u x (hj.trans hl)
  have hc := congrArg (R.propagate S j l) (duhamel hA ρ u x hl)
  rw [map_sub,map_add,map_add,propagate_comp S hj hl le_rfl] at hc
  rw [gaussian_split hA ρ hj hl,quadratic_split hA ρ hj hl,accumulate_split S hj hl] at he
  rw [eq_add_of_sub_eq he,
    show R.propagate S j l (u l) = _ from eq_add_of_sub_eq hc,residualBand]
  abel

theorem linear_full (hA : A.Regular) (ρ : ℝ) (hj : j ≤ R.J) (x : R.Inputs) :
    R.linearBand hA ρ j R.J x = R.gaussianField hA ρ j x := by
  rw [gaussian_split hA ρ hj le_rfl,gaussian_initial,map_zero,zero_add]

theorem pair_full (hA : A.Regular) (ρ : ℝ) (hj : j ≤ R.J) (x : R.Inputs) :
    R.pairBand hA ρ j R.J x x = R.quadraticField hA ρ j x x := by
  rw [quadratic_split hA ρ hj le_rfl,quadratic_initial,map_zero,zero_add]

theorem Controlled.residual_sum (h : R.Controlled hA ρ D C u x) (j l : ℕ) :
    ‖R.residualBand hA ρ j l u x‖ ≤
      interpCost S * (C * R.spacing R.J ^ (-12/5:ℝ)) *
        ∑ r ∈ R.band j l, R.spacing r ^ (47/100:ℝ) := by
  unfold residualBand
  apply (norm_sum_le ..).trans
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_assoc]
  exact (propagate_le S j _).trans (mul_le_mul_of_nonneg_left (h.errors r) (interpCost_nonneg _))

end KS.Tile.Route
