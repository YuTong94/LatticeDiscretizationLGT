import KSRefinement.BracketMoment
import KSRefinement.NormalTests

/-!
# Converting a moment estimate on the history into a finite test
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
open Averaging
variable {X Y : Type} [Fintype X] [Fintype Y] {H G U V : ℝ}
open Shell (CoefficientBound)
variable {K : X → R.Plane j → ℝ} {L : Y → R.Plane j → ℝ} {W : X → Y → ℝ}
variable {K L : Y → R.Plane j → ℝ} {B : ℝ}
open Shell.Chaos
variable {m : ℕ}
variable {f : R.Inputs → ℝ} {a b : ℝ}

theorem Moment.mono (h : R.Moment f m C) (he : C ≤ D) : R.Moment f m D :=
  ⟨h.1.trans he,h.2.1,h.2.2.trans (pow_le_pow_left₀ h.1 he _)⟩

theorem Moment.scale (h : R.Moment f m C) (a : ℝ) :
    R.Moment (fun x => a * f x) m (|a| * C) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.1,?_,?_⟩
  · simp only [mul_pow]
    exact h.2.1.const_mul _
  simp only [mul_pow,integral_const_mul]
  rw [pow_mul |a|,sq_abs,← pow_mul]
  exact mul_le_mul_of_nonneg_left h.2.2 (by rw [pow_mul]; positivity)

theorem Moment.tail (h : R.Moment f m C) (ha : 0 < a) (hc : 2*C ≤ a) :
    R.joint.real {x | a ≤ |f x|} ≤ exp (-(m:ℝ)) := by
  apply moment_tail h.2.1 ha
  apply h.2.2.trans
  rw [pow_mul]
  have hh := pow_le_pow_left₀ (mul_nonneg zero_le_two h.1) hc 2
  exact pow_le_pow_left₀ (sq_nonneg _) (by linarith only [hh]) _

theorem Moment.test (h : R.Moment f m C) (hf : Measurable f)
    (ha : 0 < a) (hc : 2*C ≤ a) : R.TailTest f a m := ⟨hf,h.tail ha hc⟩

end KS.Tile.Route
