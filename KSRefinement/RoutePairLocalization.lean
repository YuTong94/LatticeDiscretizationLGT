import KSRefinement.RoutePairProfile
import KSRefinement.RouteWickPair

/-!
# Spatial localization of the symmetrized quadratic shell coefficients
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


namespace Kernels
variable (h : Kernels hA k ρ) {r : Fin R.J}

theorem paired_localized (hj : j ≤ r.val) (hp : r ≤ p) (q : Fin R.J)
    (z : R.Index × R.Index) :
    Localized (R.bothOrders (R.pairPart hA ρ j r p q) z) h.shellRate (R.spacing p)
      (h.pairPointCost * R.spacing r * R.strength p * R.strength q) := by
  obtain ⟨a,ha,hb⟩ := h.pair_inputs r p q z.1 z.2
  have hC := h.pairSize_nonneg r p q
  have hv := response_both ha hb h.shellRate_pos (R.spacing_pos p)
    (h.spacing_rate hp) hC (h.step r) (R.microDepth r)
  have ht := hv.regrid_keep (Cube.side_factor N (R.stride _ r.isLt).1.le)
    (Cube.side_factor T (R.stride _ r.isLt).1.le)
  have hg := ht.scale (mul_nonneg (R.side_pos r).le
    (inv_nonneg.mpr (show (0:ℝ) ≤ 2 by norm_num)))
  have hS := R.side_pos r
  have hd := h.d.nonneg
  have hc := hg.prolong S n (R.span hj r.isLt.le).1 h.shellRate_pos h.shellRate_small
    (spacing_mono hp p.isLt.le) (by positivity)
  rw [h.pair_scale] at hc
  let B := (R.rule hA r).adjustedSecond (N*2^(R.L (r.val+1)).i)
    (T*2^(R.L (r.val+1)).i) (R.microDepth r)
  let f := fun a b => B (R.oneInput hA ρ r p a) (R.oneInput hA ρ r q b)
  change Localized (R.propagate S j r ((R.side r * (2:ℝ)⁻¹) •
      R.insertStep r (f z.1 z.2)) +
    R.propagate S j r ((R.side r * (2:ℝ)⁻¹) • R.insertStep r (f z.2 z.1))) _ _ _
  rw [← map_add,← smul_add,← map_add]
  exact hc

theorem paired_row (hj : j ≤ r.val) (p q : Fin R.J) :
    ∀ e, ∑ z, |R.bothOrders (R.pairPart hA ρ j r p q) z e| ≤
      2*(h.second * R.spacing r * R.strength p * R.strength q) :=
  bothOrders_row _ (pair_part_family h hj p q).row

end Kernels
end KS.Tile.Route
