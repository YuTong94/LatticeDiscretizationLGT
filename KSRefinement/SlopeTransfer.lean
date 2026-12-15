import KSRefinement.CenterGap
import KSRefinement.PairedSlopes

/-!
# Locality of the stationary first variation

Both arguments of the first variation change with the background.
Compare the scalar values along the paired stationary segments and
interpolate at their common initial parameter.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Decay Smooth Set Real Box
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A B : Interaction S} {k m N T M P : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U : SpaceTime N T} {W : SpaceTime M P} {z : Point N T} {y : Point M P}
  {R η C D L : ℝ} (Q : ShellChart A k) (G : ShellChart B k)

theorem slope_transfer (hA : A.Regular) (ha : Q.R.Adequate) (hB : B.Regular)
    (hb : G.R.Adequate) :
    ∃ s η C : ℝ, 0 < s ∧ 0 < η ∧ 0 ≤ C ∧
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
      ∀ (U : SpaceTime N T) (W : SpaceTime M P),
      Axial.Regular s (lift U) → Axial.Regular s (lift W) →
      ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R →
      Box.Fits N T R → Box.Fits M P R → Agrees z y R (lift U) (lift W) →
      ∀ i, coarseRoot N T k i = z →
        |G.siteSlope m U (Q.centerGap G m U) i -
          G.siteSlope m W (Q.centerGap G m W) (copyFine k z y i)| ≤ C * exp (-η*R) := by
  obtain ⟨H⟩ := hard_control ha
  obtain ⟨J⟩ := hard_control hb
  obtain ⟨a,α,C,ha',_,hα,_,_,_,hc,hx⟩ := Q.center_transfer hA H
  obtain ⟨b,β,D,hb',hb'',hβ,hβ',hμ,_,hd,hw⟩ := G.center_transfer hB J
  obtain ⟨r,hr,hg⟩ := Q.gap_small G
  obtain ⟨L,hl,hf⟩ := G.site_bound hB hb 2
  obtain ⟨M₀,hm,hv⟩ := B.initial hB
  let θ := min α β
  have he := lt_min hα hβ
  have hj : θ ≤ β := min_le_right ..
  obtain ⟨E,hE,hp⟩ := G.planted_transfer J he.le (hj.trans hβ')
    (hj.trans (by linarith [S.positive])) (add_nonneg hd (add_nonneg hc hd)) hm.le
  refine ⟨min r (min a b),θ/2,2*E+(L+L),lt_min hr (lt_min ha' hb'),half_pos he,by positivity,?_⟩
  intro N T M P _ _ _ _ m U W hu hw' z y R hR hz hy heq i hi
  have h₁ := hu.weaken (show min r (min a b) ≤ b from (min_le_right ..).trans (min_le_right ..))
  have h₂ := hw'.weaken (show min r (min a b) ≤ b from (min_le_right ..).trans (min_le_right ..))
  have hu' : G.near U := h₁.weaken hb''
  have hv' : G.near W := h₂.weaken hb''
  have hx' := (hx N T M P m U W
    (hu.weaken ((min_le_right ..).trans (min_le_left ..)))
    (hw'.weaken ((min_le_right ..).trans (min_le_left ..))) z y R hz hy heq).weaken
      he.le (min_le_left ..) le_rfl le_rfl
  have hw'' := (hw N T M P m U W h₁ h₂ z y R hz hy heq).weaken he.le hj le_rfl le_rfl
  have h₃ := hg N T m U (hu.weaken (min_le_left ..))
  have h₄ := hg M P m W (hw'.weaken (min_le_left ..))
  have hu₀ := G.on_segment (h₃.trans_le (min_le_right ..)) m U
  have hw₀ := G.on_segment (h₄.trans_le (min_le_right ..)) m W
  refine paired_slopes hR he.le hl (h₃.le.trans (min_le_left ..))
    (h₄.le.trans (min_le_left ..)) (fun t ht => hf N T m U hu' i _ (hu₀ t ht))
    (fun t ht => hf M P m W hv' _ _ (hw₀ t ht)) ?_
  intro t ht
  have hpos : dist (Flat.position z) (rootPos N T k i) = 0 := by
    change dist _ (Flat.position (coarseRoot N T k i)) = _
    rw [hi,dist_self]
  have hh := hp N T M P m U W hu' hv' z y R hz hy heq _ _ (hu₀ t ht) (hw₀ t ht)
    (Q.gap_segment G hz hy hx' hw'' ht) _ (hv m) (t := 0) (by norm_num) i (hpos.trans_le hR)
  rw [hpos,sub_zero] at hh
  exact hh

end KS.Tile.ShellChart
