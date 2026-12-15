import KSRefinement.RouteLinearFamily

/-!
# Coarse and fresh contributions to the joint Gaussian input

With r the output spacing, a shell p in the incoming data has
amplitude at most a constant times r divided by the square root of p.
There is no contribution from an index finer than the output.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]

abbrev oneInput (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (r p : Fin R.J)
    (a : R.Index) :=
  R.gaussianInput hA ρ r (R.projectShell p (R.impulse a))

theorem input_vanish (hA : A.Regular) (ρ : ℝ) (hp : p < r) (x : R.Inputs) :
    R.gaussianInput hA ρ r (R.projectShell p x) = 0 := by
  rw [← map_zero (R.gaussianInput hA ρ r)]
  exact input_congr _ _ fun l hl => projectShell_other (show l ≠ p by
    intro he; subst l; exact not_le.mpr hp hl) _

theorem fresh_input_family (h : Kernels hA k ρ) (r p : Fin R.J) :
    Spatial.Family (R.shellPos r)
      (fun a => R.normalScale ρ r (R.projectShell p (R.impulse a) r))
      (√ρ * R.spacing r * R.strength p) (R.area p) := by
  by_cases he : r = p
  · subst r
    simp only [projectShell_self]
    have ht := (R.impulse_family p).scale (sqrt_nonneg (R.variance ρ p))
    rw [mul_one] at ht
    rw [← R.normal_size p h.positive]
    exact ht
  simp only [projectShell_other he,map_zero]
  exact Spatial.Family.zero _ (mul_nonneg (mul_nonneg (sqrt_nonneg _)
    (R.spacing_pos _).le) (R.strength_pos _).le) (R.area_nonneg _)

theorem joint_family (h : Kernels hA k ρ) (r p : Fin R.J) :
    Spatial.Family (R.jointPos r)
      (fun a => readInput (R.oneInput hA ρ r p a))
      (h.joint * R.spacing r * R.strength p) (R.area p) := by
  have hG := (gaussian_family h (r.val+1) p).scale (R.spacing_pos (r.val+1)).le
  have hf := fresh_input_family h r p
  apply (hG.inputs hf).mono
  have ht := mul_le_mul_of_nonneg_right (parent_spacing r)
    (mul_nonneg h.linear_nonneg (R.strength_pos p).le)
  exact (add_le_add ht le_rfl).trans_eq (by unfold Kernels.joint; ring)

end KS.Tile.Route
