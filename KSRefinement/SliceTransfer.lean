import KSRefinement.SliceBounds

/-!
# Comparing the disintegration and energy coordinates on the retained set

The two solutions of (5) may be defined using different inverse domains.
Uniqueness identifies them on the overlap. The auxiliary cutoff and the
inner bump in the Haar coordinates are handled explicitly.
-/
noncomputable section
namespace KS.Flat
open Cube Wilson Grid Torus Axial Decay Metric Set
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {b c δ ε ω ℓ : ℝ}
  {R : Radii k} {d : MorseParameters} {B : Bond N T → SU2}
  {x y : Source N T k → ℝ} {f : (Source N T k → ℝ) → ℝ}

namespace SliceBounds
variable (h : SliceBounds R d δ ε ω ℓ) (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c)
  (hv : d.Valid N T k (coarseField B) δ f x)
include h

theorem output (hc : 2*c ≤ δ^2) : 2*c ≤ R.σ^2 :=
  hc.trans (pow_le_pow_left₀ h.coarse h.regular _)

include hv

omit h in
theorem nearby (hy : ‖y-x‖ ≤ d.a) :
    HardSolution (coarseField B) d.r d.C δ y := by
  apply hv.1.solve
  linarith [norm_sub_norm_le y x,hv.1.minimum.interior]

theorem close_size (hy : ‖y-x‖ ≤ ℓ) :
    ‖hardSolve N T k (coarseField B) d.r y‖ < min R.d (1/3) := by
  refine (nearby hv (hy.trans h.range)).size.trans_lt (lt_of_le_of_lt ?_ h.coordinate)
  apply mul_le_mul_of_nonneg_left _ (mul_pos zero_lt_two d.bound).le
  linarith [norm_sub_norm_le y x,hv.1.minimum.size]

include hc hB

theorem inside (hb : 2*b ≤ ε^2) (hy : y ∈ R.region B b ω) : ‖y-x‖ < d.domain := by
  exact (norm_sub_le _ _).trans_lt ((add_le_add
    (R.outer_bound (h.output hc) hB h.fine hb hy) hv.1.minimum.size).trans_lt h.outer)

theorem transfer (hb : 2*b ≤ ε^2) (hy : y ∈ R.region B b ω) :
    hardSolve N T k (coarseField B) R.r y = hardSolve N T k (coarseField B) d.r y := by
  have hh := nearby hv ((h.inside hc hB hv hb hy).trans d.window.inside).le
  obtain ⟨_,he,hk,_⟩ := (R.selected_iff (h.output hc) hB).mp hy.1
  exact hh.unique _ ((R.selected_size (h.output hc) hB h.fine hb hy.1).trans
    (h.cutoff.trans (min_le_left ..))) he hk

omit hv in
theorem bump (hb : 2*b ≤ ε^2) (hy : y ∈ R.region B b ω) :
    innerCut R.d (hardSolve N T k (coarseField B) R.r y) = 1 :=
  innerCut_one R.valid.size.box.pos ((R.selected_size (h.output hc) hB h.fine hb hy.1).trans
    (h.cutoff.trans (min_le_right ..)))

theorem close_transfer (hy : ‖y-x‖ ≤ ℓ) :
    hardSolve N T k (coarseField B) R.r y = hardSolve N T k (coarseField B) d.r y := by
  have hh := R.valid.localChart (h.output hc) hB
  have hz := nearby hv (hy.trans h.range)
  have hs := ((h.close_size hv hy).le.trans (min_le_left ..)).trans R.valid.size.outer
  have he := (hh.exact _ hs).mpr hz.exact
  have hr := (rectify_iff _ _ hh.chart.right _ y).mpr ⟨he,hz.kernel⟩
  rw [hardSolve,levelMap,← hr]
  exact hh.chart.undo hs

theorem normal_bound (hy : ‖y-x‖ ≤ ℓ) : y ∈ normalWindow (normalProject k B) ω := by
  have hh := R.valid.localChart (h.output hc) hB
  have hn := hh.bound.projection.norm hh.chart.decay.le hh.cost.le (y-x)
  change ‖normalProject k B *ᵥ (y-x)‖ ≤ R.C*‖y-x‖ at hn
  rw [normalProject,Matrix.mulVec_sub,hv.1.kernel,sub_zero] at hn
  rw [normalWindow,Set.mem_preimage,mem_closedBall_zero_iff,normalProject]
  exact hn.trans
    ((mul_le_mul_of_nonneg_left hy hh.cost.le).trans h.projection)

theorem close_change (hy : ‖y-x‖ ≤ ℓ) :
    ‖hardSolve N T k (coarseField B) d.r y - hardSolve N T k (coarseField B) d.r x‖ ≤
      2*R.C*ℓ := by
  have hh := R.valid.localChart (h.output hc) hB
  have ha (v : Source N T k → ℝ) (ht : ‖v-x‖ ≤ ℓ) :
      rectify (baseMatrix N T k (coarseField B)) (hardSection N T k (coarseField B))
        (hard N T k (coarseField B)) (hardSolve N T k (coarseField B) d.r v) =
      hardKernel N T k (coarseField B) *ᵥ v := by
    have hsol := nearby hv (ht.trans h.range)
    have hs := ((h.close_size hv ht).le.trans (min_le_left ..)).trans R.valid.size.outer
    exact (rectify_iff _ _ hh.chart.right _ _).mpr ⟨(hh.exact _ hs).mpr hsol.exact,hsol.kernel⟩
  have hx : ‖x-x‖ ≤ ℓ := by simpa using h.radius.le
  have hd := hh.chart.lower
    (((h.close_size hv hy).le.trans (min_le_left ..)).trans R.valid.size.outer)
    (((h.close_size hv hx).le.trans (min_le_left ..)).trans R.valid.size.outer)
  rw [ha y hy,ha x hx,← Matrix.mulVec_sub] at hd
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left
    ((hh.kernelRows.norm hh.chart.decay.le hh.cost.le (y-x)).trans
      (mul_le_mul_of_nonneg_left hy hh.cost.le)) zero_le_two)

end SliceBounds
end KS.Flat
