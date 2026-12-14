import KSRefinement.MassCalculus

/-!
# The diameter norm of a tensor in output-cell units

A location may carry additional labels. Its distance to a different
label in the same cell may be zero. In (3) the number of slots is fixed,
while the space of locations is allowed to be infinite.
-/

noncomputable section
namespace KS.Cluster
open Rooted Real Finset
open scoped Classical

structure Distance (X : Type) where
  d : X → X → ℕ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

variable {X I J K : Type} [Fintype I] [Fintype J] [Fintype K]

abbrev Array (X I : Type) := (I → X) → ℝ

namespace Distance
variable (D : Distance X)
def diam (x : I → X) : ℕ := univ.sup fun i => univ.sup fun j => D.d (x i) (x j)

theorem le_diam (x : I → X) (i j : I) : D.d (x i) (x j) ≤ D.diam x :=
  (le_sup (f := fun b => D.d (x i) (x b)) (mem_univ j)).trans
    (le_sup (f := fun a => univ.sup fun b => D.d (x a) (x b)) (mem_univ i))

theorem diam_le {x : I → X} {r : ℕ} (h : ∀ i j, D.d (x i) (x j) ≤ r) : D.diam x ≤ r :=
  Finset.sup_le fun i _ => Finset.sup_le fun j _ => h i j

theorem diam_comp (x : I → X) (u : J → I) : D.diam (x ∘ u) ≤ D.diam x :=
  D.diam_le fun i j => D.le_diam x (u i) (u j)

def w (μ : ℝ) (x : I → X) : ℝ := exp (μ * D.diam x)
theorem positive (μ : ℝ) (x : I → X) : 0 < D.w μ x := exp_pos _

theorem w_comp {μ : ℝ} (h : 0 ≤ μ) (x : I → X) (u : J → I) :
    D.w μ (x ∘ u) ≤ D.w μ x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (D.diam_comp x u)) h)

def pin (μ : ℝ) (f : Array X I) (i : I) (a : X) (x : I → X) :=
  if x i = a then D.w μ x * |f x| else 0

theorem pin_nonneg (μ : ℝ) (f : Array X I) (i : I) (a : X) (x : I → X) :
    0 ≤ D.pin μ f i a x := by
  rw [pin]
  split
  · exact mul_nonneg (D.positive _ _).le (abs_nonneg _)
  exact le_rfl

end Distance

variable {D : Distance X} {μ ν A B : ℝ} {f g : Array X I}

structure Bound (D : Distance X) (μ : ℝ) (f : Array X I) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  mass : ∀ i a, Mass (D.pin μ f i a) A

namespace Bound

theorem entry (hf : Bound D μ f A) (i : I) (x : I → X) : D.w μ x * |f x| ≤ A := by
  simpa only [Distance.pin,if_pos rfl] using (hf.mass i (x i)).entry x

theorem mono (hf : Bound D μ f A) (h : A ≤ B) : Bound D μ f B :=
  ⟨hf.nonneg.trans h,fun i a => (hf.mass i a).mono h⟩

theorem smaller (hf : Bound D μ f A) (h : ∀ x, |g x| ≤ |f x|) : Bound D μ g A := by
  refine ⟨hf.nonneg,fun i a => (hf.mass i a).smaller (D.pin_nonneg _ _ _ _) fun x => ?_⟩
  simp only [Distance.pin]
  split
  · exact mul_le_mul_of_nonneg_left (h x) (D.positive _ _).le
  exact le_rfl

theorem weaken (hf : Bound D μ f A) (h : ν ≤ μ) : Bound D ν f A := by
  refine ⟨hf.nonneg,fun i a => (hf.mass i a).smaller (D.pin_nonneg _ _ _ _) fun x => ?_⟩
  simp only [Distance.pin]
  split
  · exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))) (abs_nonneg _)
  exact le_rfl

theorem zero (D : Distance X) (μ : ℝ) (I : Type) [Fintype I] :
    Bound D μ (0 : Array X I) 0 := by
  refine ⟨le_rfl,fun i a => Mass.of_sums (D.pin_nonneg _ _ _ _) fun s => ?_⟩
  simp [Distance.pin]

theorem add (hf : Bound D μ f A) (hg : Bound D μ g B) : Bound D μ (f+g) (A+B) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,fun i a =>
    ((hf.mass i a).add (hg.mass i a)).smaller (D.pin_nonneg _ _ _ _) fun x => ?_⟩
  simp only [Distance.pin,Pi.add_apply]
  split
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (D.positive _ _).le
  exact le_of_eq (zero_add _).symm

theorem scale (hf : Bound D μ f A) (r : ℝ) : Bound D μ (r • f) (|r| * A) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.nonneg,fun i a =>
    ((hf.mass i a).scale (abs_nonneg r)).smaller (D.pin_nonneg _ _ _ _) fun x => ?_⟩
  simp only [Distance.pin,Pi.smul_apply,smul_eq_mul,abs_mul]
  split <;> exact le_of_eq (by ring)

end Bound
end KS.Cluster
