import KSRefinement.MorseInverseJet

/-!
# Higher derivative estimates on the entire Gaussian space

After the smooth cutoff all arguments are in the interior balls used
for the derivative estimates. None of the bounds depend on the probe.
-/
noncomputable section
namespace KS
open Flat Smooth Decay Grid Block
open scoped Classical
set_option synthInstance.maxSize 1024

theorem Smooth.AtBound.compCost_nonneg {B : ℝ} (n : ℕ) (hb : 0 ≤ B) (A : ℝ) :
    0 ≤ compCost n B A := by
  unfold compCost
  positivity

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k N T : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} (Q : ShellChart A k)

def displacement (m : ℕ) (U : SpaceTime N T) := Q.backward m U ∘ trimBox Q.P.u

theorem displacement_eq (m : ℕ) (U : SpaceTime N T) (w : Source N T k → ℝ) :
    Q.displacement m U w = Q.input m U w - Q.center m U := by
  rw [input,globalInput,Function.comp_apply,fromMorse,add_sub_cancel_left]
  rfl

theorem displacement_inner (hu : Q.near U) (m : ℕ) (w : Source N T k → ℝ) :
    ‖Q.displacement m U w‖ < Q.innerRadius :=
  Q.backward_inner hu (trimBox_tight Q.P.cutoff w) m

theorem displacement_bound (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ w, AtBound n (Q.displacement m U) w C := by
  obtain ⟨D,_,hd⟩ := trimBox_bound Q.P.cutoff n
  obtain ⟨C,hc,h⟩ := Q.backward_bound hA hR n
  refine ⟨AtBound.compCost n C D,AtBound.compCost_nonneg n hc D,?_⟩
  intro N T _ _ m U hu w
  exact (h N T m U hu _ (trimBox_tight Q.P.cutoff w)).comp (hd _ w)

theorem input_bound (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ w, AtBound n (Q.input m U) w C := by
  obtain ⟨C,hc,h⟩ := Q.displacement_bound hA hR n
  refine ⟨Q.d.a+C,add_nonneg Q.d.radius.le hc,?_⟩
  intro N T _ _ m U hu w
  exact (AtBound.const (Q.center_control hu m).1.minimum.interior.le).add (h N T m U hu w)

theorem free_bound (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ w, AtBound n (Q.free m U) w C := by
  obtain ⟨D,_,hd⟩ := Q.input_bound hA hR n
  obtain ⟨C,hc,h⟩ := Q.solution_bound hR n
  refine ⟨AtBound.compCost n C D,AtBound.compCost_nonneg n hc D,?_⟩
  intro N T _ _ m U hu w
  exact (h N T m U hu _ (Q.input_inside hu m w)).comp (hd N T m U hu w)

end Tile.ShellChart
end KS
