import KSRefinement.RouteCentering

/-!
# Vanishing of equal-color pairs

A half-turn multiplies an input coordinate by its color sign.
When two coordinates have the same color their signs cancel, even
when the coordinates occur at different levels. The output must
then be invariant under every half-turn, hence zero.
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

def impulse (R : Route N T n k) (a : R.Index) : R.Inputs :=
  R.assemble (Flat.unit a)

def coeff (R : Route N T n k) {I : Type} [Fintype I]
    (B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ))
    (e : I × Fin 3) (a b : R.Index) : ℝ :=
  B (R.impulse a) (R.impulse b) e

omit [NeZero N] [NeZero T] in
theorem turn_impulse (R : Route N T n k) (a : R.Index) (d : Fin 3) :
    R.turn d (R.impulse a) = if a.2.2 = d then R.impulse a else -R.impulse a := by
  have hh (b : R.Index) :
      halfTurn d b.2.2 (Flat.unit a b) =
        (if a.2.2 = d then Flat.unit a b else -Flat.unit a b) := by
    by_cases h : b = a
    · subst b
      rfl
    simp [Flat.unit,Pi.single_eq_of_ne h,halfTurn]
  funext i j
  convert hh ⟨i,j⟩ using 1
  split <;> rfl

omit [NeZero N] [NeZero T] in
theorem ColorForm.same_color (h : R.ColorForm B) (e : I × Fin 3) {a b : R.Index}
    (hab : a.2.2 = b.2.2) : R.coeff B e a b = 0 := by
  obtain ⟨d,hd⟩ := exists_ne e.2
  have hh := h d (R.impulse a) (R.impulse b)
  rw [turn_impulse,turn_impulse,hab] at hh
  have he : B (R.impulse a) (R.impulse b) = rotate d (B (R.impulse a) (R.impulse b)) := by
    split at hh
    · exact hh
    simpa only [map_neg,ContinuousLinearMap.neg_apply,neg_neg] using hh
  have hi := congrFun he e
  rw [rotate,halfTurn,if_neg hd.symm] at hi
  unfold coeff
  linarith

omit [NeZero N] [NeZero T] in
theorem ColorForm.diagonal (h : R.ColorForm B) (e : I × Fin 3) (a : R.Index) :
    R.coeff B e a a = 0 := h.same_color e rfl

theorem input_expansion (x : R.Inputs) :
    x = ∑ a : R.Index, R.flatten x a • R.impulse a := by
  have ha : ∑ a : R.Index, R.flatten x a • Flat.unit a = R.flatten x := by
    funext e
    simp [Flat.unit,Pi.single_apply]
  have h := congrArg R.assemble ha
  rw [map_sum] at h
  simpa only [map_smul,impulse,assemble_flatten] using h.symm

theorem coeff_sum (B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ))
    (e : I × Fin 3) (x y : R.Inputs) :
    B x y e = ∑ a : R.Index, ∑ b : R.Index,
      R.coeff B e a b * R.flatten x a * R.flatten y b := by
  conv_lhs => rw [input_expansion x,input_expansion y]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,coeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end KS.Tile.Route
