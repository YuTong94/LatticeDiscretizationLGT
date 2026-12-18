import KSRefinement.RouteKernels

/-!
# Coefficients of a single propagated Gaussian shell

The physical scaling gives a row bound proportional to the inverse
square root of the shell spacing. The spatial area of each column
is bounded by the square of the parent spacing.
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

theorem insert_family {p : Fin R.J}
    {F : E → Output (N*2^(R.L (p.val+1)).i) (T*2^(R.L (p.val+1)).i) (R.Delta p) → ℝ}
    (a : Spatial.Family (coarsePos _ _) F C β) :
    Spatial.Family (R.fieldPos p) (fun i => R.insertStep p (F i)) C β :=
  a.regrid (Cube.side_factor N (R.stride _ p.isLt).1.le)
    (Cube.side_factor T (R.stride _ p.isLt).1.le)

theorem propagate_family (S : Block.Schedule) {F : E → R.Conn l} (hj : j ≤ l)
    (hl : l ≤ R.J) (a : Spatial.Family (R.fieldPos l) F C β) :
    Spatial.Family (R.fieldPos j) (fun i => R.propagate S j l (F i)) (interpBound S*C) β :=
  a.interpolate S n (R.span hj hl).1

theorem fresh_family (h : Kernels hA k ρ) (p : Fin R.J) :
    Spatial.Family (R.fieldPos p) (fun a => R.fresh hA ρ p (R.impulse a p))
      (chartBound h.d * √ρ * R.strength p) (R.area p) := by
  have ha := (R.impulse_family p).scale (sqrt_nonneg (R.variance ρ p))
  have hb := ha.noise (h.step p) (R.microDepth p)
  have hc := (insert_family (p := p) hb).scale (R.side_pos p).le
  rw [mul_one] at hc
  have he : R.side p * (chartBound h.d * √(R.variance ρ p)) =
      chartBound h.d * √ρ * R.strength p := by
    rw [normal_size R _ h.positive]
    nth_rw 2 [← one_mul (chartBound h.d)]
    rw [← R.side_spacing p]
    ring
  rw [he] at hc
  exact hc

theorem gaussian_single (hA : A.Regular) (ρ : ℝ) (j : ℕ) (p : Fin R.J) (x : R.Inputs) :
    R.gaussianField hA ρ j (R.projectShell p x) =
      if j ≤ p.val then R.propagate S j p (R.fresh hA ρ p (x p)) else 0 := by
  rw [gaussian_sum,sum_eq_single p]
  · rw [projectShell_self]
  · intro i _ hi
    rw [projectShell_other hi,map_zero,map_zero,ite_self]
  simp

theorem gaussian_family (h : Kernels hA k ρ) (j : ℕ) (p : Fin R.J) :
    Spatial.Family (R.fieldPos j)
      (fun a => R.gaussianField hA ρ j (R.projectShell p (R.impulse a)))
      (h.linear * R.strength p) (R.area p) := by
  simp only [gaussian_single]
  by_cases hj : j ≤ p.val
  · simp only [ite_eq_left hj]
    have hf := propagate_family S hj p.isLt.le (fresh_family h p)
    rw [← mul_assoc] at hf
    exact hf
  simp only [ite_eq_right hj]
  exact Spatial.Family.zero _ (mul_nonneg h.linear_nonneg (R.strength_pos _).le) (R.area_nonneg _)

end KS.Tile.Route
