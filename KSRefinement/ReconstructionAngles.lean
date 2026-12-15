import KSRefinement.ReconstructionReference
import KSRefinement.ReconstructionLocal

/-!
# Exponential locality of the reconstructed link logarithms
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real

def readAngles (m : ℕ) (U : SpaceTime N T) (w : Source N T k → ℝ) :=
  absoluteField (lift U) (Q.free m U w)

theorem angle_locality (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost,
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R → Box.Fits N T R → Box.Fits M P R →
    Agrees z y R (lift U) (lift W) →
    ∀ (v : Source N T k → ℝ) (w : Source M P k → ℝ), Box.Matches z y R v w →
    ∀ i, pairRoot N T k i = z →
      |Q.readAngles m U v i - Q.readAngles m W w (copyAxis k z y i)| ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨s,hs,a,h⟩ := Q.reconstruction_locality hA ha
  obtain ⟨C,hc,hg⟩ := Cube.move_lipschitz Q.P.cap
  refine ⟨min s (Q.P.σ/2),lt_min hs (half_pos Q.P.small),
    ⟨a.rate,C*a.size,a.pos,mul_nonneg hc a.nonneg⟩,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hr hz hy he v w hm i hi
  have hu' : Q.near U := hu.weaken (min_le_right ..)
  have hw' : Q.near W := hw.weaken (min_le_right ..)
  have hh := h _ _ _ _ m U W (hu.weaken (min_le_left ..)) (hw.weaken (min_le_left ..))
    z y R hr hz hy he v w hm
  let u := extract i.1 (Q.free m U v)
  let u' := extract (copyFree k z y i.1) (Q.free m W w)
  have hu₀ : ‖u‖ ≤ Q.P.cap := (extract_bound _ _).trans (Q.cap_bound hu' m v)
  have hw₀ : ‖u'‖ ≤ Q.P.cap := (extract_bound _ _).trans (Q.cap_bound hw' m w)
  have hu₁ : ‖u-u'‖ ≤ a.size * exp (-a.rate*R) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg a.nonneg (exp_pos _).le)).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact hh (i.1,j) hi
  let g := sampledRef M P k (lift W) (copyFree k z y i.1)
  change |Cube.move (sampledRef N T k (lift U) i.1) u i.2 - Cube.move g u' i.2| ≤
    C*a.size * exp (-a.rate*R)
  rw [central_ref he hr hi,mul_assoc,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (Cube.move g u - Cube.move g u') i.2).trans
    ((hg g u u' hu₀ hw₀).trans (mul_le_mul_of_nonneg_left hu₁ hc))

end KS.Tile.ShellChart
