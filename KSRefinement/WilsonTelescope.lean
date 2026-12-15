import KSRefinement.WilsonCoefficients
import KSRefinement.WilsonPatchConstant

/-!
# Telescoping the constant-array cancellation

A pair of shifted factors is reduced to one shifted factor
times one signed first difference. A missing leg has zero weight.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Smooth Finset
variable (f : Data N) (x : Vertex N) (o : Component)

abbrev Pair := {s : Slot × Slot // s.1.2 ≠ s.2.2}

def center (f : Data N) (x : Vertex N) : Vector := fun o => f o x

theorem pair_sum (p : Patch) :
    secondTerm (law o) p = ∑ s : Pair, coeff o s.val.1 s.val.2 * (p s.val.1 * p s.val.2) := by
  rw [coefficient_sum,← Fintype.sum_prod_type
    (fun u : Slot × Slot => coeff o u.1 u.2 * (p u.1 * p u.2))]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u : Slot × Slot => u.1.2 ≠ u.2.2)]
  rw [sum_eq_zero (s := (univ : Finset {u : Slot × Slot // ¬u.1.2 ≠ u.2.2})) (by
    intro s _
    rw [coeff_zero o (not_ne_iff.mp s.property),zero_mul]),add_zero]

omit [NeZero N] in
theorem pair_difference :
    secondTerm (law o) (patch x f) =
      ∑ s : Pair, coeff o s.val.1 s.val.2 *
        (patch x f s.val.1 * (patch x f s.val.2 - f (channel s.val.2) x) +
          f (channel s.val.2) x * (patch x f s.val.1 - f (channel s.val.1) x)) := by
  have hh := flat_second o (center f x)
  rw [← sub_zero (secondTerm _ _),← hh,pair_sum,pair_sum,← sum_sub_distrib]
  simp only [flat,center]
  exact sum_congr rfl fun _ _ => by ring

def leg (s : Slot) (b : Bool) : Arm := if b then s.1.1 else s.1.2.1

def base (N : ℕ) (s : Slot) (b : Bool) : Vertex N := if b then 0 else dir N s.1.1

def next (N : ℕ) (s : Slot) (b : Bool) : Vertex N :=
  if b then axis ((leg s b).getD 0) else -axis ((leg s b).getD 0)

def used (s : Slot) (b : Bool) : ℝ := if leg s b = none then 0 else 1

omit [NeZero N] in
theorem next_step (s : Slot) (b : Bool) : step (next N s b) := by
  refine ⟨(leg s b).getD 0,?_⟩
  unfold next
  split <;> simp

theorem telescope (s : Slot) :
    (∑ b : Bool, used s b * diff (next N s b) (move (base N s b) (f (channel s))) x) =
      (N:ℝ) * (patch x f s - f (channel s) x) := by
  rcases s with ⟨⟨a,b,i⟩,c⟩
  rw [Fintype.sum_bool,diff_apply,diff_apply,move_apply,move_apply,move_apply,move_apply,patch_apply]
  cases a <;> cases b <;> simp [used,next,leg,offset,base,dir,sub_eq_add_neg,add_comm,add_assoc,
    add_left_comm]
  ring

end KS.SpatialFlow.Local
