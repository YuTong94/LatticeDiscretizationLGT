import KSRefinement.ClusterBox

/-!
# Derivative terms of bounded reach in the three-dimensional cover

Distances between fine positions are divided by the grouping factor
before charging the exponential norm. For a fixed slot the other
positions may occupy the entire indicated box. This estimate absorbs
the old root, long tree paths, and all direction and color labels.
-/

noncomputable section
namespace KS.Cluster
open Rooted
open Cover (Component Site size cell)
open scoped Classical

variable {I Y : Type} [Fintype I] {s : ℕ}

def blocks (s : ℕ) := cellDistance (fun y : Component => cell s y.1.1)

theorem block_dist (hs : 0 < s) (x y : Site) :
    (size (cell s x - cell s y) : ℝ) ≤ size (x-y) / (s:ℝ) + 1 := by
  have hp : (0:ℤ) < s := by exact_mod_cast hs
  let u : Cover.Child s := fun i => ⟨(y i % s).toNat,by
    have := Int.emod_lt_of_pos (y i) hp
    omega⟩
  have he : cell s x - cell s y = Cover.ancestor u (x-y) := by
    funext i
    have h : Cover.anchor u i = y i % (s:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
    rw [Cover.ancestor,h,Pi.sub_apply,Pi.sub_apply,
      show x i - y i + y i % (s:ℤ) = x i + s * -(y i / (s:ℤ)) by
        have := Int.mul_ediv_add_emod (y i) s
        linear_combination this]
    rw [Int.add_mul_ediv_left _ _ hp.ne']
    rfl
  rw [he]
  exact Cover.ancestor_bound hs _ _

theorem block_diam (hs : 0 < s) (x : I → Component) :
    ((blocks s).diam x:ℝ) ≤ cover.diam x / (s:ℝ) + 1 := by
  by_cases hi : Nonempty I
  · obtain ⟨i,_,h⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
      (fun i => Finset.univ.sup (fun j => (blocks s).d (x i) (x j)))
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
      (fun j => (blocks s).d (x i) (x j))
    rw [Distance.diam,h,hj]
    exact (block_dist hs (x i).1.1 (x j).1.1).trans (add_le_add_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cover.le_diam x i j)) (Nat.cast_nonneg s)) _)
  have := not_nonempty_iff.mp hi
  simp [Distance.diam]

def boxCost (B l : ℕ) := (((5:ℝ)+2*B)^3 * 9)^l

theorem box_cost (l B r : ℕ) :
    ((2*((2*r+B:ℕ):ℝ)+1)^3 * 9)^l ≤ boxCost B l * (1+(r:ℝ))^(3*l) := by
  have h : 2*((2*r+B:ℕ):ℝ)+1 ≤ (5+2*(B:ℝ)) * (1+r) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) r]
  rw [boxCost,pow_mul,← mul_pow,mul_right_comm _ (9:ℝ),← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 3) (by norm_num)) l

/-- Data for one term of a differentiated coordinate monomial, before
multiplication by the input coefficient. -/
structure PathTerms (I : Type) [Fintype I] (r : Y → ℕ) where
  term : Y → Array Component I
  power : ℕ
  cost : ℝ
  margin : ℕ
  nonneg : 0 ≤ cost
  entry : ∀ y x, |term y x| ≤ cost * (1+(r y:ℝ))^power
  reach : ∀ y x, term y x ≠ 0 → cover.diam x ≤ 2*r y + margin

namespace PathTerms
variable {r : Y → ℕ} (P : PathTerms I r)

def compress (hs : 0 < s) : Compressed (blocks s) I r (s:ℝ) where
  term := P.term
  power := 3 * Fintype.card I + P.power
  cost := boxCost P.margin (Fintype.card I) * P.cost
  nonneg := mul_nonneg (by unfold boxCost; positivity) P.nonneg
  margin := (P.margin:ℝ)/s+1
  charges := by
    intro y
    have h := mul_nonneg P.nonneg (pow_nonneg (show 0 ≤ 1+(r y:ℝ) by positivity) P.power)
    refine (box_mass (blocks s) h _ (P.entry y) (P.reach y)).mono ?_
    rw [pow_add,mul_mul_mul_comm (boxCost _ _)]
    exact mul_le_mul_of_nonneg_right (box_cost _ _ _) h
  inside := by
    intro y x hx
    refine (block_diam hs x).trans ((add_le_add_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (P.reach y x hx)) (Nat.cast_nonneg s)) _).trans_eq ?_)
    push_cast
    ring

end PathTerms
end KS.Cluster
