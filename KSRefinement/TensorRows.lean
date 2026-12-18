import KSRefinement.JetBound
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Products of independent leg sums on the covering lattice

Each leg has an absolute mass Aᵢ and a weighted mass at most Aᵢ B.
With the maximum leg radius of (3), the tensor needs the extra factor
B only once. All sums here are over arbitrary index types, so winding
translates on the cover need no finite-range convention.
-/

noncomputable section
namespace KS.Rooted
open Finset Real

variable {L : Type} {k : ℕ}

def tensor (F : Fin k → L → ℝ) (x : Fin k → L) : ℝ := ∏ i, F i (x i)

theorem tensor_sum {F : Fin k → L → ℝ} {a : Fin k → ℝ}
    (h : ∀ i, HasSum (F i) (a i)) : HasSum (tensor F) (∏ i, a i) := by
  induction k with
  | zero => simpa only [tensor,Finset.univ_eq_empty,prod_empty] using hasSum_unique (tensor F)
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => L)
    have hr := ih (F := fun i => F i.succ) (a := fun i => a i.succ) fun i => h i.succ
    rw [← e.hasSum_iff,Fin.prod_univ_succ]
    refine ((h 0).mul hr (summable_mul_of_summable_norm ?_ ?_)).congr_fun ?_
    · simpa only [Real.norm_eq_abs] using (h 0).summable.abs
    · simpa only [Real.norm_eq_abs] using hr.summable.abs
    rintro ⟨x,y⟩
    simp [tensor,e,Fin.consEquiv,Fin.prod_univ_succ]

def radius (r : L → ℕ) (x : Fin k → L) : ℕ := univ.sup (fun i => r (x i))

theorem le_radius (r : L → ℕ) (x : Fin k → L) (i : Fin k) : r (x i) ≤ radius r x :=
  le_sup (f := fun i => r (x i)) (mem_univ i)

def weight (μ : ℝ) (r : L → ℕ) (x : L) : ℝ := exp (μ * r x)

theorem weight_pos (μ : ℝ) (r : L → ℕ) (x : L) : 0 < weight μ r x := exp_pos _

/-- Absolute convergence is part of the estimate. -/
structure Mass (f : L → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ f i
  summable : Summable f
  bound : (∑' i, f i) ≤ A

namespace Mass
variable {f g : L → ℝ} {A B c : ℝ}

theorem pos (h : Mass f A) : 0 ≤ A := (tsum_nonneg h.nonneg).trans h.bound

theorem mono (h : Mass f A) (hab : A ≤ B) : Mass f B :=
  ⟨h.nonneg,h.summable,h.bound.trans hab⟩

theorem smaller (h : Mass f A) (hg : ∀ i, 0 ≤ g i) (hgf : ∀ i, g i ≤ f i) : Mass g A := by
  have hs := Summable.of_nonneg_of_le hg hgf h.summable
  exact ⟨hg,hs,(hs.tsum_le_tsum hgf h.summable).trans h.bound⟩

theorem scale (h : Mass f A) (hc : 0 ≤ c) : Mass (fun i => c * f i) (c*A) :=
  ⟨fun i => mul_nonneg hc (h.nonneg i),h.summable.mul_left _,
    by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left h.bound hc⟩

theorem sum {ι : Type} {s : Finset ι} {F : ι → L → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Mass (F i) (a i)) :
    Mass (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, a i) := by
  have hh := hasSum_sum (s := s) (f := F) (a := fun i => ∑' x, F i x)
    fun i hi => (h i hi).summable.hasSum
  exact ⟨fun x => sum_nonneg fun i hi => (h i hi).nonneg x,hh.summable,
    hh.tsum_eq.trans_le (sum_le_sum fun i hi => (h i hi).bound)⟩

theorem product {F : Fin k → L → ℝ} {a : Fin k → ℝ} (h : ∀ i, Mass (F i) (a i)) :
    Mass (tensor F) (∏ i, a i) := by
  have hh := tensor_sum (F := F) (a := fun i => ∑' x, F i x)
    (fun i => (h i).summable.hasSum)
  exact ⟨fun x => prod_nonneg fun i _ => (h i).nonneg _,hh.summable,
    hh.tsum_eq.trans_le (prod_le_prod₀ (fun i _ => tsum_nonneg (h i).nonneg)
      (fun i _ => (h i).bound))⟩

end Mass

variable {μ : ℝ} {r : L → ℕ} {A B : ℝ}

/-- The two versions of a single leg bound use the same A. -/
structure Leg (μ : ℝ) (r : L → ℕ) (f : L → ℝ) (A B : ℝ) : Prop where
  plain : Mass (fun x => |f x|) A
  weighted : Mass (fun x => weight μ r x * |f x|) (B*A)

theorem tensor_weighted (hk : 0 < k) {F : Fin k → L → ℝ} {a : Fin k → ℝ}
    (h : ∀ i, Leg μ r (F i) (a i) B) :
    Mass (fun x => weight μ (radius r) x * |tensor F x|) (k * (B * ∏ i, a i)) := by
  let G := fun (j i : Fin k) (x : L) =>
    (if i = j then weight μ r x else 1) * |F i x|
  have hm (j i : Fin k) : Mass (G j i) ((if i = j then B else 1) * a i) := by
    by_cases hi : i = j
    · simpa only [G,ite_eq_left hi] using (h i).weighted
    simpa only [G,ite_eq_right hi,one_mul] using (h i).plain
  have hp (j : Fin k) : Mass (tensor (G j)) (B * ∏ i, a i) := by
    have H := Mass.product (hm j)
    rwa [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ _)] at H
  have hs := Mass.sum (s := univ) (F := fun j => tensor (G j)) (a := fun _ => B * ∏ i, a i)
    fun j _ => hp j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  refine hs.smaller (fun x => mul_nonneg (weight_pos _ _ _).le (abs_nonneg _)) fun x => ?_
  obtain ⟨j,hj,he⟩ := univ.exists_mem_eq_sup ⟨⟨0,hk⟩,mem_univ _⟩ (fun i => r (x i))
  apply le_trans _ (single_le_sum (f := fun i => tensor (G i) x)
    (fun i _ => (hp i).nonneg x) hj)
  simp only [tensor,G,prod_mul_distrib,prod_ite_eq',ite_eq_left hj,Finset.abs_prod]
  exact le_of_eq (by unfold weight radius; rw [he])

end KS.Rooted
