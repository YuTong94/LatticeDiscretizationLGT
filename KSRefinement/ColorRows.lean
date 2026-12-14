import KSRefinement.TreeSum

/-!
# The three real color components

The flat-background Hessian acts identically in each component.
In a fixed color row the intermediate color is forced, so there is no
factor of three at each scale.
-/

noncomputable section
namespace KS.Cover
open Rooted

abbrev Component := Edge × Fin 3

def radius (i : Component) := edgeRadius i.1

def color (P : Edge → Edge → ℝ) (i j : Component) :=
  if i.2 = j.2 then P i.1 j.1 else 0

theorem color_sub (P Q : Edge → Edge → ℝ) : color (P - Q) = color P - color Q := by
  funext i j
  by_cases h : i.2 = j.2 <;> simp [color,h]

private theorem collapse {c : Fin 3} {f : Component → ℝ} {a : ℝ}
    (hz : ∀ i, c ≠ i.2 → f i = 0) (h : HasSum (fun e => f (e,c)) a) :
    HasSum f a := by
  have hi : Function.Injective (fun e : Edge => (e,c)) := fun _ _ he => congrArg Prod.fst he
  exact (hi.hasSum_iff (fun i hi => hz _ fun he => hi ⟨i.1,Prod.ext rfl he⟩)).mp h

private theorem color_mass {P : Edge → Edge → ℝ} {b : Edge → ℝ} {A : ℝ} {i : Component}
    (h : Mass (fun j => b j * |P i.1 j|) A) (hb : ∀ j, 0 ≤ b j) :
    Mass (fun j => b j.1 * |color P i j|) A := by
  let f (j : Component) := b j.1 * |color P i j|
  have hh : HasSum f (∑' j, b j * |P i.1 j|) := by
    apply collapse (c := i.2)
    · intro j hj
      simp [f,color,hj]
    simpa only [f,color,if_true] using h.summable.hasSum
  exact ⟨fun _ => mul_nonneg (hb _) (abs_nonneg _),hh.summable,hh.tsum_eq.trans_le h.bound⟩

theorem color_bound {P : Edge → Edge → ℝ} {μ n C : ℝ}
    (h : LiftBound edgeRadius μ n C P) :
    LiftBound radius μ n C (color P) := by
  refine ⟨h.decay,h.scale,h.constant,fun i => ⟨?_,?_⟩⟩
  · have ht := color_mass (i := i) (P := P) (b := fun _ => 1)
      (A := C * loss n (edgeRadius i.1)) (by simpa using (h.leg i.1).plain)
      (fun _ => zero_le_one)
    simpa only [one_mul,radius] using ht
  exact color_mass (i := i) (b := weight μ edgeRadius) (h.leg i.1).weighted
    fun _ => (weight_pos _ _ _).le

theorem color_compose {P Q R : Edge → Edge → ℝ}
    (h : ∀ i j, HasSum (fun e => P i e * Q e j) (R i j)) (i j : Component) :
    HasSum (fun e => color P i e * color Q e j) (color R i j) := by
  refine collapse (c := i.2) (fun e he => by simp [color,he]) ?_
  by_cases he : i.2 = j.2
  · simpa only [color,he,if_true] using h i.1 j.1
  simp [color,he]
  exact hasSum_zero

end KS.Cover
