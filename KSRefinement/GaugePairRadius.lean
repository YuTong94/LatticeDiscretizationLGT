import KSRefinement.CarriedDraw

/-!
# Pairing every coarse frame before drawing a fluctuation
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube Wilson MeasureTheory
open scoped Classical Matrix ENNReal NNReal
set_option synthInstance.maxSize 2048

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}
  {b c ε t : ℝ}
local notation "Φ" => sourceSpin N T k g

variable {δ : ℝ}

omit [NeZero N] [NeZero T] in
theorem gauge_support (h : lift W = Axial.gauge g (lift U)) (c : ℝ) :
    W ∈ Trial.support _ _ c ↔ U ∈ Trial.support _ _ c := by
  change lift W ∈ Tile.good c ↔ lift U ∈ Tile.good c
  rw [h,good_gauge]

variable (Q) in
theorem gauge_pair_radius :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
    ColorInvariant S.μ (A.atRatio m) → ∀ (U W : SpaceTime N T) (g : Frame),
    Period N T g → lift W = Axial.gauge g (lift U) →
    ∀ b c δ ε : ℝ, 0 < δ → δ ≤ s → 0 < ε → ε ≤ s → 2*c ≤ δ^2 → 2*b ≤ ε^2 →
    U ∈ Trial.support _ _ c → Q.GaugePair m U W g b c ε := by
  obtain ⟨r,hr,h⟩ := Q.frame_radius
  have hp := Q.R.valid.size.box.pos
  obtain ⟨v,hv,hv'⟩ := small_multiple (sharpCost k) (show 0 < Q.R.d/8 by positivity)
  refine ⟨min (min r Q.R.σ) v,lt_min (lt_min hr Q.R.valid.size.curvature) hv,?_⟩
  intro N T _ _ m hcolor U W g hg hw b c δ ε hd hd' he he' hc hb hu
  have hl := hd'.trans (min_le_left ..)
  have hδ := hl.trans (min_le_left ..)
  have hσ := hl.trans (min_le_right ..)
  have hw' := (gauge_support hw c).mpr hu
  have heq : lift U = Axial.gauge g⁻¹ (lift W) := by
    rw [hw,Binary.gauge_mul,inv_mul_cancel]
    funext a
    simp [Axial.gauge]
  exact ⟨h N T m hcolor U W g (Cube.belongs hd hc hu |>.weaken hδ) hg hw,
    h N T m hcolor W U g⁻¹ (Cube.belongs hd hc hw' |>.weaken hδ)
      (fun _ _ e => congrArg Inv.inv (hg _ _ e)) heq,
    hc.trans (pow_le_pow_left₀ hd.le hσ _),hu,hw',he,hb,
    (hv' ε he.le (he'.trans (min_le_right ..))).le⟩

end KS.Tile.ShellChart
