import KSRefinement.RouteNormalLaw
import KSRefinement.RouteSpin

/-!
# Centering of quadratic contributions on the full product law

The projections onto distinct shells can be inserted independently
in the two arguments. Centering holds before any restrictions on
the individual draws are imposed.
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

variable {I : Type} [Fintype I]
  {B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ)}

def ColorForm (R : Route N T n k) {I : Type} [Fintype I]
    (B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ)) :=
  ∀ d x y, B (R.turn d x) (R.turn d y) = rotate d (B x y)

theorem ColorForm.centered (h : R.ColorForm B) (e : I × Fin 3) :
    (∫ x, B x x e ∂R.joint) = 0 := by
  obtain ⟨d,hd⟩ := exists_ne e.2
  have hp := R.turn_preserves d
  have hm : AEStronglyMeasurable (fun x => B x x e) (R.joint.map (R.turn d)) := by
    rw [hp.map_eq]
    exact (joint_bilinear_integrable B e).aestronglyMeasurable
  have hh := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at hh
  have he (x) : B (R.turn d x) (R.turn d x) e = -(B x x e) := by
    rw [h d,rotate,halfTurn,if_neg hd.symm]
  simp only [he,integral_neg] at hh
  linarith

def projectShell (R : Route N T n k) (i : Fin R.J) : R.Inputs →L[ℝ] R.Inputs :=
  ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.proj j else 0

omit [NeZero N] [NeZero T] in
theorem projectShell_turn (d : Fin 3) (i : Fin R.J) (x : R.Inputs) :
    R.projectShell i (R.turn d x) = R.turn d (R.projectShell i x) := by
  funext j
  change (if j = i then ContinuousLinearMap.proj j else (0 : R.Inputs →L[ℝ] (R.Axes j → ℝ)))
      (R.turn d x) = rotate d ((if j = i then ContinuousLinearMap.proj j else
        (0 : R.Inputs →L[ℝ] (R.Axes j → ℝ))) x)
  split
  · rfl
  simp only [ContinuousLinearMap.zero_apply,rotate_zero]

theorem ColorForm.shells (h : R.ColorForm B) (i l : Fin R.J) :
    R.ColorForm (B.bilinearComp (R.projectShell i) (R.projectShell l)) := by
  intro d x y
  change B (R.projectShell i (R.turn d x)) (R.projectShell l (R.turn d y)) = _
  rw [projectShell_turn,projectShell_turn,h d]
  rfl

theorem source_color (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (i : Fin R.J) : R.ColorForm (R.quadraticSource hA ρ i) :=
  fun d => source_rotate hA hc ρ d i

theorem quadratic_color (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (hj : j ≤ R.J) : R.ColorForm (R.quadraticField hA ρ j) :=
  fun d => quadratic_rotate hA hc ρ d hj

theorem source_centered (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (r i l : Fin R.J) (e : Target (N*2^(R.L r).i) (T*2^(R.L r).i)) :
    (∫ x, R.quadraticSource hA ρ r (R.projectShell i x) (R.projectShell l x) e ∂R.joint) = 0 :=
  ((source_color hA hc ρ r).shells i l).centered e

theorem quadratic_centered (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (hj : j ≤ R.J) (e : Target (N*2^(R.L j).i) (T*2^(R.L j).i)) :
    (∫ x, R.quadraticField hA ρ j x x e ∂R.joint) = 0 :=
  (quadratic_color hA hc ρ hj).centered e

end KS.Tile.Route
