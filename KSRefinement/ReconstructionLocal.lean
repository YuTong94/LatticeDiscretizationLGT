import KSRefinement.FreeSiteTransfer

/-!
# Locality of the full single-step reconstruction

Matching backgrounds and matching normal coordinates in a common
box determine every central free coordinate up to an exponential
error. This includes both nonlinear inverse substitutions.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real

theorem reconstruction_locality (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost,
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R → Box.Fits N T R → Box.Fits M P R →
    Agrees z y R (lift U) (lift W) →
    ∀ (v : Source N T k → ℝ) (w : Source M P k → ℝ), Matches z y R v w →
    ∀ i, pairRoot N T k i = z →
      |Q.free m U v i - Q.free m W w (copyAxis k z y i)| ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨B⟩ := Q.comparison_scale hA ha
  obtain ⟨L,hl,h₀⟩ := Q.backward_transfer hA ha B
  have ht := half_le_self B.pos.le
  have he := half_pos B.pos
  have hb := add_nonneg B.nonneg hl
  refine ⟨B.radius,B.small,⟨B.rate/2,_,he,Q.displacement_nonneg B.hard (B.rate/2) hb⟩,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hr hz hy h v w hm i hi
  have hu' : Q.near U := hu.weaken B.near
  have hw' : Q.near W := hw.weaken B.near
  have hi₀ := h₀ N T M P m U W hu hw z y R hz hy h v w hm
  have hi₁ := Q.input_transfer B he.le ht hu hw h hi₀
  have hi₂ := Q.displacement_transfer B.hard hu' hw' (Q.input_inside hu' m v)
    (Q.input_inside hw' m w) hz hy h he.le (ht.trans B.constraint) hb hi₁
  have hd : dist (Flat.position z) (finePos N T k i) = 0 := by
    change dist _ (Flat.position (pairRoot N T k i)) = _
    rw [hi,dist_self]
  have hf := hi₂.error i
  rw [Pi.sub_apply,matches_copy hz hy _ i (hd.trans_le hr),clearance,hd,sub_zero,
    max_eq_right hr] at hf
  exact hf

end KS.Tile.ShellChart
