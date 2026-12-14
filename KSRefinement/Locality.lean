import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential summation of connected tensor contractions, §4.5

Fix a root x. An assignment a records all other indices of a partial
contraction. A new vertex attaches at a location determined by (x,a).
Its remaining indices are a fresh tuple b. Iterating attach in a spanning
tree order costs the product of the vertex bounds. Additional shared
indices may be identified afterwards by restricting the set of assignments.
-/

noncomputable section
namespace KS.Locality
open Real Finset

/-- A row bound for a tensor with one index fixed. The other indices may
have any finite product type A. The length may majorize the diameter. -/
structure Row (X A : Type) [Fintype A] (η : ℝ) where
  value : X → A → ℝ
  length : X → A → ℝ
  cost : ℝ
  nonneg : 0 ≤ cost
  bound : ∀ x, ∑ a, exp (η * length x a) * |value x a| ≤ cost

variable {X A B : Type} [Fintype A] [Fintype B] {η : ℝ}

/-- With the root fixed, the empty product has cost one. -/
def start (X : Type) (η : ℝ) : Row X Unit η where
  value _ _ := 1
  length _ _ := 0
  cost := 1
  nonneg := zero_le_one
  bound _ := by simp

/-- The attaching location may depend on all earlier indices. -/
def Row.attach (f : Row X A η) (g : Row X B η) (site : X → A → X) :
    Row X (A × B) η where
  value x u := f.value x u.1 * g.value (site x u.1) u.2
  length x u := f.length x u.1 + g.length (site x u.1) u.2
  cost := f.cost * g.cost
  nonneg := mul_nonneg f.nonneg g.nonneg
  bound x := by
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (f.bound x) g.nonneg)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.bound (site x a))
      (mul_nonneg (exp_pos _).le (abs_nonneg _)))
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_add, exp_add, abs_mul]
    ring

theorem Row.restrict (f : Row X A η) (hη : 0 ≤ η) (x : X)
    (s : Finset A) (d : A → ℝ) (hd : ∀ a ∈ s, d a ≤ f.length x a) :
    ∑ a ∈ s, exp (η * d a) * |f.value x a| ≤ f.cost := by
  refine le_trans ?_ (f.bound x)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ s) (fun _ _ _ => mul_nonneg (exp_pos _).le (abs_nonneg _)))
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd a ha) hη)) (abs_nonneg _)

/-- All assignments reaching distance R have exponentially small total weight. -/
theorem Row.tail (f : Row X A η) (hη : 0 ≤ η) (x : X)
    (s : Finset A) {R : ℝ} (hs : ∀ a ∈ s, R ≤ f.length x a) :
    ∑ a ∈ s, |f.value x a| ≤ f.cost * exp (-(η*R)) := by
  have h := f.restrict hη x s (fun _ => R) hs
  rw [← Finset.mul_sum, mul_comm] at h
  rw [exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (exp_pos _)).mpr h

/-- Summing internal variables at fixed output indices preserves the bound.
The disjoint fibers of label are enforced with a finite sum of indicators. -/
theorem Row.contract (f : Row X A η) (hη : 0 ≤ η) (x : X)
    (s : Finset A) (label : A → B) [DecidableEq B] (d : B → ℝ)
    (hd : ∀ a ∈ s, d (label a) ≤ f.length x a) :
    ∑ b, exp (η*d b) * |∑ a ∈ s, if label a = b then f.value x a else 0| ≤ f.cost := by
  calc
    _ ≤ ∑ b, exp (η*d b) * ∑ a ∈ s, |if label a = b then f.value x a else 0| :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs _ _) (exp_pos _).le
    _ = ∑ a ∈ s, exp (η*d (label a)) * |f.value x a| := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp [apply_ite abs, mul_ite]
    _ ≤ f.cost := f.restrict hη x s (d ∘ label) hd

/-- Matrix multiplication is one attachment followed by contraction. -/
theorem matrix_product [Fintype X] [PseudoMetricSpace X]
    (f g : Row X X η) (hη : 0 ≤ η)
    (hf : ∀ x y, dist x y ≤ f.length x y)
    (hg : ∀ x y, dist x y ≤ g.length x y) (x : X) :
    ∑ z, exp (η * dist x z) * |∑ y, f.value x y * g.value y z| ≤ f.cost * g.cost := by
  classical
  have h := (f.attach g (fun _ y => y)).contract hη x Finset.univ Prod.snd (dist x)
    (fun a _ => (dist_triangle x a.1 a.2).trans (add_le_add (hf x a.1) (hg a.1 a.2)))
  simpa [Fintype.sum_prod_type, Row.attach] using h

theorem Row.support_tail (f : Row X A η) (hη : 0 ≤ η) (x : X)
    {R : ℝ} (hs : ∀ a, f.length x a < R → f.value x a = 0) :
    ∑ a, |f.value x a| ≤ f.cost * exp (-(η*R)) := by
  classical
  let s := Finset.univ.filter (fun a => R ≤ f.length x a)
  refine le_trans (le_of_eq (Finset.sum_subset (Finset.subset_univ s) ?_).symm)
    (f.tail hη x s (fun a ha => (Finset.mem_filter.mp ha).2))
  intro a ha hn
  exact abs_eq_zero.mpr (hs a (lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨ha, h⟩)))

/-- A change of matrix coefficients outside a ball has exponentially small
effect on the inverse at the root. The weighted inverse bounds are inputs.
No estimate depends on the number of sites. -/
theorem resolvent_local [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (f g e : Row X X η) (hη : 0 ≤ η)
    (hf : ∀ x y, dist x y ≤ f.length x y)
    (hg : ∀ x y, dist x y ≤ g.length x y)
    (he : ∀ x y, dist x y ≤ e.length x y)
    (A B : Matrix X X ℝ) (hA : (Matrix.of f.value) * A = 1)
    (hB : B * (Matrix.of g.value) = 1)
    (heq : (Matrix.of e.value) = B - A)
    (x : X) (R : ℝ)
    (hloc : ∀ i j, dist x i < R → dist x j < R → A i j = B i j) :
    ∑ z, |f.value x z - g.value x z| ≤ f.cost * e.cost * g.cost * exp (-(η*R)) := by
  let t := (f.attach e (fun _ i => i)).attach g (fun _ p => p.2)
  have ht : ∀ a, t.length x a < R → t.value x a = 0 := by
    rintro ⟨⟨i,j⟩,z⟩ h
    change f.length x i + e.length i j + g.length j z < R at h
    have hi : dist x i < R := by
      linarith [hf x i, he i j, hg j z, dist_nonneg (x := i) (y := j),
        dist_nonneg (x := j) (y := z)]
    have hj : dist x j < R := by
      linarith [hf x i, he i j, hg j z, dist_triangle x i j, dist_nonneg (x := j) (y := z)]
    have hz : e.value i j = 0 := by
      change (Matrix.of e.value) i j = 0
      rw [heq, Matrix.sub_apply, hloc i j hi hj, sub_self]
    change f.value x i * e.value i j * g.value j z = 0
    rw [hz, mul_zero, zero_mul]
  have hid : (Matrix.of f.value) * (Matrix.of e.value) * (Matrix.of g.value) =
      (Matrix.of f.value) - (Matrix.of g.value) := by
    rw [heq, Matrix.mul_sub, Matrix.sub_mul, hA, Matrix.mul_assoc, hB, Matrix.mul_one, Matrix.one_mul]
  refine le_trans ?_ (t.support_tail hη x ht)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro z _
  have helem := congrArg (fun u : Matrix X X ℝ => u x z) hid.symm
  change f.value x z - g.value x z = (Matrix.of f.value * Matrix.of e.value * Matrix.of g.value) x z at helem
  rw [helem, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.abs_sum_le_sum_abs _ _

end KS.Locality
