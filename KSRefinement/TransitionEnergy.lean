import KSRefinement.RootTransition

/-!
# The error of changing the root is quadratically small in curvature

The comparison holds before summing over roots. The local cost on the
right includes the exponential tail and is summable uniformly on tori.
-/

noncomputable section
namespace KS.SlabTime
open Axial Real Finset
open Cover (Site Edge Field shift tree edgeRadius)

variable {N : ℕ} {c δ : ℝ} {y : Site} {U : Links}

def reserve (c : ℝ) := exponent c / 4

theorem reserve_pos (hc : Short c) : 0 < reserve c :=
  div_pos (exponent_pos hc.1) (by norm_num)

def changeScale (hc : Short c) := mismatchCost * Rooted.allowance (reserve_pos hc) 4

def errorPrice (hc : Short c) :=
  densityCost c * (changeScale hc * Cover.volume (exponent c / 2))^2

theorem errorPrice_nonneg (hc : Short c) : 0 ≤ errorPrice hc :=
  mul_nonneg (densityCost_pos hc.1).le (sq_nonneg _)

theorem mismatch_damped (hc : Short c) (h : Axial.Regular δ U) (hn : 0 ≤ δ)
    (hy : y ∈ Block.near) (x : Site) (i : Fin 3) (e : Edge) :
    Cover.damped (exponent c) (mismatch x y U i) e ≤
      changeScale hc * δ * √(Grid.charge (reserve c) U x) *
        exp (-(exponent c/2) * edgeRadius e) := by
  have hm := reserve_pos hc
  have h₁ := mismatch_local h hn hy i e x
  have h₂ := Rooted.allowance_bound hm 4 (edgeRadius e)
  have h₃ := Grid.local_sqrt hm U x (edgeRadius e)
  have hp := mismatchCost_pos
  have hq := Rooted.allowance_pos hm 4
  have he := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hp.le)
    hn) h₃ (sqrt_nonneg _) (by positivity)
  unfold Cover.damped
  refine (mul_le_mul_of_nonneg_right (h₁.trans he) (exp_pos _).le).trans_eq ?_
  have heq : exp (reserve c * edgeRadius e) * exp (reserve c * edgeRadius e) *
      exp (-exponent c * edgeRadius e) = exp (-(exponent c/2) * edgeRadius e) := by
    rw [← exp_add,← exp_add,reserve]
    congr 1
    ring
  rw [← heq,changeScale]
  ring

theorem mismatch_size (hc : Short c) (h : Axial.Regular δ U) (hn : 0 ≤ δ)
    (hy : y ∈ Block.near) (x : Site) (i : Fin 3) :
    sizeAtRoot c (mismatch x y U i) ≤
      changeScale hc * Cover.volume (exponent c/2) * δ * √(Grid.charge (reserve c) U x) := by
  have hs := (mismatch_tempered x y U i).summable (exponent_pos hc.1)
  have hh := (Cover.summable_volume (half_pos (exponent_pos hc.1))).mul_left
    (changeScale hc * δ * √(Grid.charge (reserve c) U x))
  refine (hs.tsum_le_tsum (mismatch_damped hc h hn hy x i) hh).trans_eq ?_
  rw [tsum_mul_left,Cover.volume]
  ring

theorem mismatch_energy (hc : Short c) (hN : 0 < N) (h : Axial.Regular δ U) (hn : 0 ≤ δ)
    (hy : y ∈ Block.near) (x : Site) (i : Fin 3) :
    assigned N c 0 (mismatch x y U i) ≤ errorPrice hc * δ^2 * Grid.charge (reserve c) U x := by
  refine (assigned_le hc hN (mismatch_tempered x y U i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sizeAtRoot_nonneg _ _)
    (mismatch_size hc h hn hy x i) 2) (densityCost_pos hc.1).le).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (Grid.charge_nonneg _ _ _),errorPrice]
  ring

theorem change_root (hc : Short c) (hN : 0 < N) (h : Axial.Regular δ U) (hn : 0 ≤ δ)
    (hy : y ∈ Block.near) (x : Site) (i : Fin 3) :
    assigned N c (x+y) (logs (fixed x U) i) ≤
      2 * assigned N c 0 (coordinates (x+y) (fixed x U) i) +
        2 * (errorPrice hc * δ^2 * Grid.charge (reserve c) U x) := by
  have hl := logs_bounded (fixed x U) i
  rw [assigned_tree hc hN hl]
  exact (assigned_triangle hc hN (Cover.tree_tempered (Cover.shifted_bounded hl _))
    (Cover.tempered_of_bounded (coordinates_bounded _ _ _))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mismatch_energy hc hN h hn hy x i)
        zero_le_two))

theorem change_colors (hc : Short c) (hN : 0 < N) (h : Axial.Regular δ U) (hn : 0 ≤ δ)
    (hy : y ∈ Block.near) (x : Site) :
    (∑ i, assigned N c (x+y) (logs (fixed x U) i)) ≤
      2 * colorPower N c (x+y) U + 6 * (errorPrice hc * δ^2 * Grid.charge (reserve c) U x) := by
  refine (sum_le_sum (s := univ) (fun i _ => change_root hc hN h hn hy x i)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← colorPower_gauge hc hN (x+y) (treeFrame x U) U,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold colorPower fixed
  push_cast
  ring

end KS.SlabTime
