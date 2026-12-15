import KSRefinement.EquilibriumCurvature
import KSRefinement.GroupedTrace

/-!
# Interior margin of the true classical minimum

The grouping test depends on the time step and grouping length only.
All sufficiently large lengths satisfy it. The curvature threshold
may depend on the interaction and the chosen grouping length.
-/
noncomputable section
namespace KS.Tile
open Axial Flat Block Grid Trial Filter
open scoped Classical
set_option synthInstance.maxSize 1024

def SufficientGroup (c : ℝ) (k : ℕ) := 4*plaquetteFactor c k * chordLoss k ≤ 1

theorem sufficient_group {c : ℝ} (hc : 0 < c) : ∀ᶠ k : ℕ in atTop, SufficientGroup c k := by
  have hp := patchCurlCost_pos
  filter_upwards [linear_grouping hc (by positivity : 0 < 12*patchCurlCost)] with k h
  unfold SufficientGroup plaquetteFactor
  exact (le_of_eq (by ring)).trans h

variable {S : Schedule} {A : Interaction S} {k : ℕ}

theorem ShellChart.minimum_curvature (Q : ShellChart A k) (hA : A.Regular)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      ∀ δ : ℝ, 0 < δ → δ ≤ s → Axial.Regular δ (lift U) →
      Axial.Regular ((plaquetteFactor S.c k + ε)*δ)
        (background N T k (coarseField (readB U)) (Q.minFree m U)) := by
  obtain ⟨D,d,hD,hd,h⟩ := Q.equilibrium hA
  obtain ⟨u,hu,hg⟩ := equilibrium_curvature A hA k hD he
  refine ⟨min d u,lt_min hd hu,?_⟩
  intro N T _ _ m U δ hδ hs hU
  obtain ⟨p,hp⟩ := h N T m U hδ.le (hs.trans (min_le_left ..)) hU
  have hb : Axial.Regular δ (coarseField (readB U)) := by
    rw [coarseField,readB,(Torus.chart _ _).pack_read]
    exact hU
  exact hg N T (hc m) hδ (hs.trans (min_le_right ..)) (repeats _) hb hp

theorem ShellChart.curvature_gain (Q : ShellChart A k) (hA : A.Regular)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hk : SufficientGroup S.c k) :
    Q.CurvatureGain := by
  have hh := chordLoss_pos k
  obtain ⟨s,hs,h⟩ := Q.minimum_curvature hA hc (by positivity : 0 < 1/(4*chordLoss k))
  refine ⟨s,hs,?_⟩
  intro N T _ _ m U δ hd hu hv
  apply (h N T m U δ hd hu hv).weaken
  have he : plaquetteFactor S.c k ≤ 1/(4*chordLoss k) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact (le_of_eq (by ring)).trans (show 4*plaquetteFactor S.c k * chordLoss k ≤ 1 from hk)
  refine (mul_le_mul_of_nonneg_right (add_le_add_right he (1/(4*chordLoss k))) hd.le).trans_eq ?_
  field_simp
  ring

theorem eventual_margin (A : Interaction S) (hA : A.Regular)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) :
    ∀ᶠ k : ℕ in atTop, ∀ Q : ShellChart A k, Q.CurvatureGain := by
  filter_upwards [sufficient_group S.short.1] with k hk Q
  exact Q.curvature_gain hA hc hk

end KS.Tile
