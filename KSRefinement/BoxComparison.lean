import KSRefinement.ShellTermTransfer
import KSRefinement.OutputComparison
import KSRefinement.BoxCoordinates
import KSRefinement.BoxGram

/-!
# Uniform interior locality at every retained loop order

A box of radius R contains the Gaussian axes up to R/3 and the
scalar roots up to 2R/3. Thus the scalar comparison has at least R/3
of room even at the outermost retained root. The axes outside the
small box are handled by exponential summability of the contraction.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Cover Grid Axial Decay Real Trial Block Box Cube Metric
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L C D : ℝ}
  {v : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

private theorem shrink {η θ r R C D : ℝ} (he : 0 ≤ θ) (ht : η ≤ θ)
    (hd : 0 ≤ D) (hc : C ≤ D) (hr : 0 ≤ r) (hx : r ≤ R) :
    C * exp (-θ*R) ≤ D * exp (-η*r) := by
  refine mul_le_mul hc (exp_le_exp.mpr ?_) (exp_pos _).le hd
  exact (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr he)).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg ht) hr)

theorem matched_data (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s η C : ℝ, 0 < s ∧ 0 < η ∧ 0 ≤ C ∧
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R → Box.Fits N T R → Box.Fits M P R →
    Agrees z y R (lift U) (lift W) →
    ∃ b : Alignment k z y (R/3), Q.MatchedData m U W b η C := by
  obtain ⟨s,θ,D,hs,hθ,hd,h₁⟩ := Q.term_transfer hA ha
  obtain ⟨u,α,F,hu,hα,hf,h₂⟩ := Q.classical_comparison hA ha
  obtain ⟨t,β,G,ht,hβ,hg,h₃⟩ := Q.gram_comparison
  let C := max D (max F G)
  let η := min θ (min α β)
  have hc : 0 ≤ C := hd.trans (le_max_left ..)
  refine ⟨min s (min u t),η,C,lt_min hs (lt_min hu ht),lt_min hθ (lt_min hα hβ),hc,?_⟩
  intro N T M P _ _ _ _ m U W hU hW z y R hR hz hy he
  have hr : 0 ≤ R/3 := by positivity
  have hr' : R/3 ≤ R := by linarith
  have h₄ : 2*(R/3) ≤ R := by linarith
  let b := alignment k z y hr (hz.lower h₄) (hy.lower h₄)
  refine ⟨b,alignment_centered k z y hr (hz.lower h₄) (hy.lower h₄),?_,?_,?_⟩
  · intro i hi
    have hl : min s (min u t) ≤ u := (min_le_right ..).trans (min_le_left ..)
    refine (h₂ N T M P m U W (hU.weaken hl) (hW.weaken hl) z y R hR hz hy he i.val hi).trans ?_
    exact shrink hα.le ((min_le_right ..).trans (min_le_left ..)) hc
      ((le_max_left ..).trans (le_max_right ..)) hr hr'
  · have hl : min s (min u t) ≤ t := (min_le_right ..).trans (min_le_right ..)
    refine (h₃ N T M P U W (hU.weaken hl) (hW.weaken hl) z y R hR hz hy he).trans ?_
    exact shrink hβ.le ((min_le_right ..).trans (min_le_right ..)) hc
      ((le_max_right ..).trans (le_max_right ..)) hr hr'
  intro j _ i v w hw
  have hi : dist (Flat.position z) (tiltPos N T k i.val) ≤ 2*(R/3) := i.property
  have hm : Matches z y R v w := fun l hl => (paired_eq hr (hz.lower h₄) (hy.lower h₄)
    hr' hy hw l hl).symm
  refine (h₁ N T M P m U W (hU.weaken (min_le_left ..)) (hW.weaken (min_le_left ..))
    z y R hz hy he v w hm j i.val (hi.trans h₄)).trans ?_
  exact shrink hθ.le (min_le_left ..) hc (le_max_left ..) hr (by linarith)

theorem output_locality (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost,
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R → Box.Fits N T R → Box.Fits M P R →
    Agrees z y R (lift U) (lift W) → ∀ l ∈ Finset.range 6,
      |Q.outputRoot m U z l - Q.outputRoot m W y l| ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨s,η,C,hs,he,hc,h⟩ := Q.matched_data hA ha
  obtain ⟨t,ht,a,H⟩ := Q.output_comparison hA ha he hc
  refine ⟨min s t,lt_min hs ht,⟨a.rate/3,a.size,div_pos a.pos (by norm_num),a.nonneg⟩,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hr hz hy h₀ l hl
  obtain ⟨b,hb⟩ := h N T M P m U W (hu.weaken (min_le_left ..)) (hw.weaken (min_le_left ..))
    z y R hr hz hy h₀
  change _ ≤ a.size * exp (-(a.rate/3)*R)
  rw [show -(a.rate/3)*R = -a.rate*(R/3) by ring]
  exact H N T M P m U W (hu.weaken (min_le_right ..)) (hw.weaken (min_le_right ..))
    z y (R/3) (by positivity) b hb l hl

end KS.Tile.ShellChart
