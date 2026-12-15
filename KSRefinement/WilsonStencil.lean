import KSRefinement.WilsonTelescope
import KSRefinement.WilsonLogLaw

/-!
# A mesh-independent family of Wilson quadratic terms
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Smooth Finset
variable (f : Data N) (x : Vertex N) (o : Component)

abbrev Index := Pair × Bool × Bool

def piece (N : ℕ) (u v : Slot) (h : u.2 ≠ v.2) (z : Vertex N) (b : Bool) : Term N where
  left := channel u
  right := channel v
  separate := h
  first := z
  last := base N v b
  dir := next N v b
  valid := next_step v b

def term (N : ℕ) (j : Index) :=
  if j.2.1 then piece N j.1.val.1 j.1.val.2 j.1.property (offset N j.1.val.1) j.2.2
  else piece N j.1.val.2 j.1.val.1 j.1.property.symm 0 j.2.2

def weight (o : Component) (j : Index) :=
  coeff o j.1.val.1 j.1.val.2 * used (if j.2.1 then j.1.val.2 else j.1.val.1) j.2.2

def stencil (N : ℕ) : Stencil N Index := ⟨term N,weight⟩

def mass := ∑ o : Component, ∑ j : Index, |weight o j|

theorem mass_nonneg : 0 ≤ mass :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem stencil_bounded (N : ℕ) : (stencil N).Bounded mass := fun o =>
  single_le_sum (f := fun a => ∑ j : Index, |weight a j|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ o)

theorem piece_sum (u v : Slot) (h : u.2 ≠ v.2) (z : Vertex N) (r : ℝ) :
    (∑ b : Bool, r * used v b * (piece N u v h z b).eval f x) =
      r * f (channel u) (x+z) * ((N:ℝ) * (patch x f v - f (channel v) x)) := by
  rw [← telescope,mul_sum]
  simp only [piece,Term.eval,Pi.mul_apply,move_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem stencil_pair (s : Pair) :
    (∑ j : Bool × Bool, weight o (s,j) * (term N (s,j)).eval f x) =
      (N:ℝ) * (coeff o s.val.1 s.val.2 *
        (patch x f s.val.1 * (patch x f s.val.2 - f (channel s.val.2) x) +
          f (channel s.val.2) x * (patch x f s.val.1 - f (channel s.val.1) x))) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [weight,term,if_true,Bool.false_eq_true,if_false]
  rw [piece_sum f x s.val.1 s.val.2 s.property (offset N s.val.1),
    piece_sum f x s.val.2 s.val.1 s.property.symm 0,add_zero]
  simp only [patch_apply]
  ring

theorem stencil_eval :
    (stencil N).eval f o x = (N:ℝ) * secondTerm (law o) (patch x f) := by
  rw [Stencil.eval,sum_apply,pair_difference,mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,stencil]
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun s _ => stencil_pair f x o s

theorem stencil_scaled :
    (N:ℝ)^3 * secondTerm (law o) (mesh N • patch x f) = (stencil N).eval f o x := by
  rw [stencil_eval,secondTerm,secondTerm,map_smul,map_smul,ContinuousLinearMap.smul_apply]
  simp only [smul_eq_mul,mesh]
  have h : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  ring

end KS.SpatialFlow.Local
