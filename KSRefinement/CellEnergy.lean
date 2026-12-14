import KSRefinement.RootPlaquette

/-!
# Cost of a single cell from its neighboring quadratic assignments
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Field curl)
open Axial Finset
open Fiber (Dir)

variable {N : ℕ} {c δ : ℝ} {U : Links}

def neighborSum (N : ℕ) (c : ℝ) (U : Links) (x : Site) :=
  ∑ y ∈ Block.near, colorPower N c (x+y) U

def localError (hc : Short c) := 486 * price c * Block.near.card * errorPrice hc

theorem localError_nonneg (hc : Short c) : 0 ≤ localError hc :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (price_pos hc.1).le)
    (Nat.cast_nonneg _)) (errorPrice_nonneg hc)

theorem face_assignment (hc : Short c) (hN : 0 < N) (h : Axial.Regular δ U) (hn : 0 ≤ δ)
    (hd : Axial.logCost * δ ≤ 1/2) (x : Site) (i : Dir) :
    2 * Axial.cost (Axial.face U x (first i) (second i)) ≤
      54 * price c * (2 * neighborSum N c U x +
        (Block.near.card:ℝ) * (6 * (errorPrice hc * δ^2 * Grid.charge (reserve c) U x))) := by
  have he := sum_le_sum (s := univ) fun j _ =>
    extraction hc hN (logs_bounded (fixed x U) j) x i
  rw [← mul_sum,sum_comm (s := univ) (t := Block.near)] at he
  refine ((root_plaquette h hd x i).trans he).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (price_pos hc.1).le))
  refine (sum_le_sum (s := Block.near) (fun y hy => change_colors hc hN h hn hy x)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rfl

theorem cell_assignment (hc : Short c) (hN : 0 < N) (h : Axial.Regular δ U) (hn : 0 ≤ δ)
    (hd : Axial.logCost * δ ≤ 1/2) (x : Site) :
    Grid.siteCost U x ≤ 162 * price c * neighborSum N c U x +
      localError hc * δ^2 * Grid.charge (reserve c) U x := by
  have hh := sum_le_sum (s := univ) fun i _ => face_assignment hc hN h hn hd x i
  rw [← mul_sum,← site_cost_eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [Nat.cast_ofNat] at hh
  unfold localError
  linarith only [hh]

end KS.SlabTime
