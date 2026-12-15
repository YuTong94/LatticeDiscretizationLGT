import KSRefinement.AssignedTaylor

/-!
# From field derivatives to the physical shell estimate

The constants in this argument precede the two periods and the
incoming ratio. The balancing identity permits a redistribution of
the classical density without changing the negative log integral.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Axial Trial Block Grid Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ}
  {Q : ShellChart A k} {Y : Assignment S} {s C R t D : ℝ}

open Real Cube
variable {ρ c : ℝ}

theorem BackgroundBounds.segment (h : BackgroundBounds Y s C)
    (H : CoverControl Y) (hr : 0 < ρ) (hc : 0 < c)
    (hD : max H.cost.size (C * (max 1 (H.linkConstant ρ c))^13) ≤ D)
    (hm : Y.admissible m)
    {w : Jets} (hi : Y.Identifies m w) (hl : l ∈ range 6)
    (ht : 0 < t) (z : Cover.Site) (U : Links) {F : ℝ}
    (hR : 0 ≤ R) (h₁ : 6*|log t| ≤ S.μ*R) (h₂ : 6*|log t| ≤ H.cost.rate*R)
    (h₃ : Box.Small (H.linkConstant ρ c * Trial.displacement t) (Box.treeInput R z U))
    (h₄ : H.linkConstant ρ c * Trial.displacement t ≤ s)
    (h₅ : |F - Y.coverRay m l (Box.treeInput R z U) 1| ≤ H.cost.size * exp (-H.cost.rate*R)) :
    Nonempty (Segment S.μ t D U w z l F (Y.coverRoot m l 0)) := by
  let x := cutField R z U
  have hd := Trial.displacement_nonneg ht
  have hs := H.linkConstant_nonneg hr hc
  have hx : ‖x‖ ≤ H.linkConstant ρ c * Trial.displacement t := norm_cut (mul_nonneg hs hd) h₃
  have hsmall := hx.trans h₄
  refine ⟨⟨R,H.cost.rate,Y.coverRay m l (angles x),h₁,h₂,
    h₅.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hD) (exp_pos _).le),
    h.segment_smooth m hl hsmall,Y.coverRay_zero ..,h.segment_coefficient H hm hi hl hR z U,?_⟩⟩
  intro u hu
  refine (h.along m hl hsmall hu).2.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx _) h.nonneg).trans ?_)
  rw [mul_pow,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ ((le_max_right ..).trans hD)) (by positivity)
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hs (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left ..) (Nat.sub_le ..))) h.nonneg

theorem BackgroundBounds.localized (h : BackgroundBounds Y s C)
    (H : CoverControl Y) (b : Balance Q Y) (hA : A.Regular) (ha : Q.R.Adequate)
    (N : ℕ) [NeZero N] (hr : 0 < ρ) (hc : 0 < c) :
    ∃ (n : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ j ≥ n, ∀ i, j ≤ i → i-j = k →
    ∀ T, ∀ [NeZero T], ∀ m, ColorInvariant S.μ (A.atRatio m) →
    Y.Identifies m (A.atRatio (m+k)) → ∀ D ≥ B,
      ∃ a : Point (N*2^j) (T*2^j) → ℕ → ℝ, ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
        Localized S.μ (localCoupling N ρ j) D (A.atRatio (m+k)) U
          (Shell.rescaleEnergy (localCoupling N ρ i) (localCoupling N ρ j)
            (Q.minimum m U) (Q.coeffs m U)) a := by
  obtain ⟨a,hp,hf⟩ := Q.uniform_formula hA ha
  obtain ⟨n,hn⟩ := H.physical_ray N hr hc h.pos
  obtain ⟨n',hn'⟩ := eventually_atTop.mp ((chordScale_zero N c).eventually
    (ge_mem_nhds (lt_min hp b.pos)))
  refine ⟨max n n',max H.cost.size (C * (max 1 (H.linkConstant ρ c))^13),
    H.cost.nonneg.trans (le_max_left ..),?_⟩
  intro j hj i hij hi T _ m hm hid D hD
  refine ⟨fun _ l => Y.coverRoot m l 0,fun U hu => ⟨Y.outputRoot m U,?_,?_⟩⟩
  · intro l hl
    have hb := (Cube.belongs (chordScale_pos N j hc) (chordScale_sq N j hc).le hu).weaken
      (hn' j ((le_max_right ..).trans hj))
    refine (hf _ _ m U (hb.weaken (min_le_left ..)) _ _ ?_ l hl).trans
      (b.balance _ _ m U (hb.weaken (min_le_right ..)) l)
    rw [localCoupling_ratio N hr hij,hi]
  intro z l hl
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hn j ((le_max_left ..).trans hj) T m (b.allowed m hm) U hu z l hl
  exact h.segment H hr hc hD (b.allowed m hm) hid hl (localCoupling_pos hr N j) _ _
    (logBox_pos H.factor_pos _).le h₁ h₂ h₃ (h₄.trans (min_le_left ..)) h₅

end KS.Tile.ShellChart
