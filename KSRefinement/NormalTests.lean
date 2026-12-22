import KSRefinement.RouteFormTail

/-!
# Simultaneous tests on the unrestricted draws

The resolution parameter is real and may depend on the tested
functional. One measurable exceptional event controls a finite
collection, with no assumption of independence between tests.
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
open Shell Shell.Chaos
variable {u a : ℝ}

def TailTest (R : Route N T n k) (f : R.Inputs → ℝ) (a u : ℝ) : Prop :=
  Measurable f ∧ R.joint.real {x | a ≤ |f x|} ≤ exp (-u)

theorem ceil_bounds (hu : 1 ≤ u) :
    (⌈u⌉₊:ℝ) ≤ 2*u ∧ exp (-(⌈u⌉₊:ℝ)) ≤ exp (-u) := by
  have hp := zero_le_one.trans hu
  exact ⟨by linarith only [Nat.ceil_lt_add_one hp,hu],
    exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))⟩

theorem linear_test (F : R.Inputs →L[ℝ] ℝ) (hu : 1 ≤ u) (ha : 0 < a)
    (hv : 16*u * squares (R.row F) ≤ a^2) : R.TailTest F a u := by
  obtain ⟨h₁,h₂⟩ := ceil_bounds hu
  refine ⟨F.continuous.measurable,(linear_tail F ⌈u⌉₊ ha ?_).trans h₂⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [h₁]) (squares_nonneg _)).trans hv

theorem ColorForm.test (h : R.ColorForm B) (e : I × Fin 3) (hu : 1 ≤ u) (ha : 0 < a)
    (hv : 512*u^2 * mass (R.coeff B e) ≤ a^2) :
    R.TailTest (fun x => B x x e) a u := by
  obtain ⟨h₁,h₂⟩ := ceil_bounds hu
  refine ⟨(measurable_pi_apply e).comp (B.continuous.clm_apply continuous_id).measurable,
    (h.tail e ⌈u⌉₊ ha ?_).trans h₂⟩
  apply le_trans _ hv
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2]

theorem simultaneous {J : Type} [Fintype J] {f : J → R.Inputs → ℝ} {a u : J → ℝ}
    (h : ∀ i, R.TailTest (f i) (a i) (u i)) :
    ∃ E : Set R.Inputs, MeasurableSet E ∧ R.joint.real E ≤ (∑ i, exp (-u i)) ∧
      ∀ x ∉ E, ∀ i, |f i x| < a i := by
  let bad := fun i => {x | a i ≤ |f i x|}
  refine ⟨⋃ i, bad i,MeasurableSet.iUnion fun i =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp (h i).1),
    (measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun i _ => (h i).2),?_⟩
  intro x hx i
  exact lt_of_not_ge fun hi => hx (Set.mem_iUnion.mpr ⟨i,hi⟩)

end KS.Tile.Route
