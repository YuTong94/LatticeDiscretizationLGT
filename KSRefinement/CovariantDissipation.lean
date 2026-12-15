import KSRefinement.CurvatureDerivative
import KSRefinement.SpatialShift

/-!
# The squared-norm identity for a section with moving parallel transports
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}

def energy (X : Section N) : SpatialHeat.Field N := fun y => ‖X y‖^2

def power (U : Config N) (X Y : Section N) (x : Vertex N) :=
  2 * ⟪(lap U X + Y) x,X x⟫

theorem HeatAt.energy_rate (h : HeatAt V P Y s t) :
    HasDerivWithinAt (fun u => energy (P u) x) (power (V t) (P t) Y x) s t := by
  simpa only [energy,power,real_inner_comm (P t x)] using (h x).norm_sq

theorem scalar_line (f : SpatialHeat.Field N) :
    SpatialHeat.line (axis i) f x =
      (f (x+axis i)-f x) + (f (x-axis i)-f x) := by
  rw [sub_eq_add_neg x]
  rfl

theorem scalar_lap (f : SpatialHeat.Field N) :
    SpatialHeat.laplace N f x = (N:ℝ)^2 *
      (SpatialHeat.line (axis 0) f x + SpatialHeat.line (axis 1) f x) := rfl

theorem scalar_at_peak {f : SpatialHeat.Field N} (h : ∀ y, f y ≤ f x) :
    SpatialHeat.laplace N f x ≤ 0 := by
  rw [scalar_lap,scalar_line,scalar_line]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (add_nonpos (add_nonpos (sub_nonpos.mpr (h _)) (sub_nonpos.mpr (h _)))
      (add_nonpos (sub_nonpos.mpr (h _)) (sub_nonpos.mpr (h _))))

theorem axis_dissipation (U : Config N) (X : Section N) :
    2*⟪(N:ℝ)^2 • line U i X x,X x⟫ + ‖plus U i X x‖^2 + ‖minus U i X x‖^2 =
      (N:ℝ)^2 * SpatialHeat.line (axis i) (energy X) x := by
  rw [scalar_line,plus_eq,minus_eq,line_eq]
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,norm_smul,Real.norm_eq_abs,Nat.abs_cast,
    mul_pow,norm_sub_sq_real,real_inner_smul_left,inner_add_left,inner_sub_left,
    real_inner_self_eq_norm_sq,up_apply,down_apply,carry_norm,energy]
  ring

def slopes (U : Config N) (X : Section N) := energy (plus U 0 X) + energy (plus U 1 X)

theorem dissipation (U : Config N) (X Y : Section N) :
    power U X Y x + slopes U X x ≤
      SpatialHeat.laplace N (energy X) x + 2*⟪Y x,X x⟫ := by
  have h₁ := axis_dissipation 0 x U X
  have h₂ := axis_dissipation 1 x U X
  rw [power,lap_eq,smul_add,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    inner_add_left,inner_add_left,scalar_lap,slopes,Pi.add_apply]
  change _ + (‖plus U 0 X x‖^2 + ‖plus U 1 X x‖^2) ≤ _
  linarith only [h₁,h₂,sq_nonneg ‖minus U 0 X x‖,sq_nonneg ‖minus U 1 X x‖]

theorem slopes_nn (U : Config N) (X : Section N) : 0 ≤ slopes U X x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem slope_le (U : Config N) (X : Section N) : ‖plus U i X x‖^2 ≤ slopes U X x := by
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_add_of_nonneg_left (sq_nonneg _)

end KS.WilsonHeat
