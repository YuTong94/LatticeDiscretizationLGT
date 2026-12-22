import KSRefinement.TensorRows

/-!
# Absolute summation with an attached index

The outer set and each fibre may be infinite. All estimates give
summability as well as bounds on the resulting series.
-/

noncomputable section
namespace KS.Rooted.Mass
open Finset
open scoped Classical

variable {X Y : Type} {f : X → ℝ} {g : Y → ℝ} {A B : ℝ}

theorem of_sums (hf : ∀ i, 0 ≤ f i) (h : ∀ s : Finset X, ∑ i ∈ s, f i ≤ A) :
    Mass f A :=
  let hs := summable_of_sum_le hf h
  ⟨hf,hs,hs.tsum_le_of_sum_le h⟩

theorem finset (h : Mass f A) (s : Finset X) : ∑ i ∈ s, f i ≤ A :=
  (h.summable.sum_le_tsum s (fun i _ => h.nonneg i)).trans h.bound

theorem entry (h : Mass f A) (x : X) : f x ≤ A := by
  simpa using h.finset {x}

theorem inject (h : Mass f A) (e : Y → X) (he : Function.Injective e)
    (hg : ∀ i, 0 ≤ g i) (hle : ∀ i, g i ≤ f (e i)) : Mass g A := by
  have hs := Summable.of_nonneg_of_le hg hle (h.summable.comp_injective he)
  exact ⟨hg,hs,(Summable.tsum_le_tsum_of_inj e he (fun x _ => h.nonneg x) hle hs h.summable).trans
    h.bound⟩

theorem add {g : X → ℝ} (h : Mass f A) (hg : Mass g B) :
    Mass (fun x => f x + g x) (A+B) := by
  refine ⟨fun x => add_nonneg (h.nonneg x) (hg.nonneg x),h.summable.add hg.summable,?_⟩
  rw [h.summable.tsum_add hg.summable]
  exact add_le_add h.bound hg.bound

theorem point (x : X) (h : 0 ≤ A) : Mass (fun i => if x = i then A else 0) A := by
  refine ⟨fun i => by split <;> first | exact h | exact le_rfl,?_,?_⟩
  · exact summable_of_ne_finset_zero (s := {x}) (fun i hi => by
      rw [mem_singleton] at hi
      exact ite_eq_right (Ne.symm hi))
  simp only [@eq_comm _ x,tsum_ite_eq,le_refl]

theorem pair {F : X → Y → ℝ} (h : Mass f A) (hf : ∀ x, Mass (F x) (f x)) :
    Mass (Function.uncurry F) A := by
  have hh := h.smaller (g := fun x => ∑' y, F x y)
    (fun x => tsum_nonneg (hf x).nonneg) (fun x => (hf x).bound)
  have hn : 0 ≤ Function.uncurry F := fun p => (hf p.1).nonneg p.2
  have hs := (summable_prod_of_nonneg hn).2 ⟨fun x => (hf x).summable,hh.summable⟩
  exact ⟨hn,hs,hs.tsum_prod.trans_le hh.bound⟩

theorem branch {F : X → Y → ℝ} (h : Mass f A) (hb : 0 ≤ B) (hf : ∀ x, Mass (F x) B) :
    Mass (fun p : X × Y => f p.1 * F p.1 p.2) (A*B) := by
  rw [mul_comm]
  apply pair (F := fun x y => f x * F x y) (h.scale hb)
  intro x
  rw [mul_comm]
  exact (hf x).scale (h.nonneg x)

theorem project {F : X → Y → ℝ} (h : Mass (Function.uncurry F) A) :
    Mass (fun y => ∑' x, F x y) A := by
  have hs := h.summable.tsum_prod
  have hh : Summable (fun y => ∑' x, F x y) := h.summable.prod_symm.prod
  refine ⟨fun y => tsum_nonneg fun x => h.nonneg (x,y),hh,?_⟩
  rw [h.summable.tsum_comm]
  exact hs.symm.trans_le h.bound

theorem integrate {F : X → Y → ℝ} (h : Mass f A) (hf : ∀ x, Mass (F x) (f x)) :
    Mass (fun y => ∑' x, F x y) A :=
  (h.pair hf).project

theorem push (h : Mass f A) (p : X → Y) :
    Mass (fun y => ∑' x, if p x = y then f x else 0) A :=
  h.integrate fun x => point (p x) (h.nonneg x)

end KS.Rooted.Mass
