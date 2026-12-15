import KSRefinement.WilsonBlockVelocity
import Mathlib.Tactic.Group

/-!
# Exact rectangular products under extension by a strip
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ}
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {u : ℝ}
open SpatialHeat
variable {D₀ D₁ : ℝ}
open FlowTransfer
variable {M m n l : ℕ} {z : Vertex M}
variable (U : Config N) (w h d : ℕ)

def rect := closeSides (sides U x w h)

theorem rect_zero : rect x U 0 h = 1 := by
  simp [rect,closeSides,sides,side_zero]

theorem rect_flat : rect x U w 0 = 1 := by
  simp [rect,closeSides,sides,side_zero]

theorem rect_unit : (rect x U 1 1 : Quat) = square U x := by
  rw [square_holonomy,rectangle_sides]
  rfl

theorem rect_right :
    rect x U (w+d) h =
      (side U x 0 w * rect (x+w • axis 0) U d h * (side U x 0 w)⁻¹) * rect x U w h := by
  simp only [rect,closeSides,sides,side_add,add_smul,← add_assoc]
  rw [add_right_comm x (h • axis 1) (w • axis 0)]
  group

theorem rect_up :
    rect x U w (h+d) =
      rect x U w h * (side U x 1 h * rect (x+h • axis 1) U w d * (side U x 1 h)⁻¹) := by
  simp only [rect,closeSides,sides,side_add,add_smul,← add_assoc]
  rw [add_right_comm x (w • axis 0) (h • axis 1)]
  group

end KS.WilsonHeat
