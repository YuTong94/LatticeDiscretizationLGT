import KSRefinement.CellEnergy

/-!
# Summing the quadratic comparison with full periodic multiplicities
-/

noncomputable section
namespace KS.SlabTime
open Axial Finset Grid
open Cover (Site Edge shift)

variable {N M T : ℕ} {c δ : ℝ}

theorem move_loop (z v : Site) (U : Links) (e : Edge) :
    loop z (Binary.translate v U) e = loop (v+z) U e := by
  rcases e with ⟨y,i⟩
  simp only [loop,Binary.translate_path,Binary.translate,Cover.shift_apply,add_assoc]

theorem color_move (N : ℕ) (c : ℝ) (z v : Site) (U : Links) :
    colorPower N c z (Binary.translate v U) = colorPower N c (v+z) U := by
  have h (i : Fin 3) : coordinates z (Binary.translate v U) i = coordinates (v+z) U i := by
    funext e
    simp only [coordinates,color,move_loop]
  simp only [colorPower,h]

theorem color_periodic {U : Links} (h : Repeats M T U) {x y : Site}
    (he : project M T x = project M T y) :
    colorPower N c x U = colorPower N c y U := by
  have hh := color_move N c y (x-y) U
  rw [h.translate (by rw [project_sub,he,sub_self]),sub_add_cancel] at hh
  exact hh.symm

variable [NeZero M] [NeZero T]

def totalPower (N : ℕ) (c : ℝ) (U : SpaceTime M T) :=
  ∑ z : Point M T, colorPower N c (Grid.site z) (Grid.lift U)

theorem totalPower_nonneg (hc : 0 < c) (N : ℕ) (U : SpaceTime M T) :
    0 ≤ totalPower N c U := sum_nonneg fun _ _ => colorPower_nonneg hc _ _ _

theorem power_shift (U : SpaceTime M T) (N : ℕ) (c : ℝ) (y : Site) :
    (∑ z : Point M T, colorPower N c (Grid.site z+y) (Grid.lift U)) = totalPower N c U := by
  let f := fun z : Point M T => colorPower N c (Grid.site z) (Grid.lift U)
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (project M T y)) f)
  refine sum_congr rfl fun z _ => color_periodic (Grid.repeats U) ?_
  rw [project_add,project_site,project_site]
  rfl

theorem neighbor_total (U : SpaceTime M T) (N : ℕ) (c : ℝ) :
    (∑ z : Point M T, neighborSum N c (Grid.lift U) (Grid.site z)) =
      Block.near.card * totalPower N c U := by
  unfold neighborSum
  rw [sum_comm]
  simp only [power_shift,sum_const,nsmul_eq_mul]

def directCost (c : ℝ) := 162 * price c * Block.near.card
def defect (hc : Short c) := localError hc * chargeCost (reserve c)

theorem directCost_pos (hc : 0 < c) : 0 < directCost c := by
  have h : 0 < Block.near.card := card_pos.mpr ⟨0,Block.near_iff.mpr (by simp [Cover.size])⟩
  exact mul_pos (mul_pos (by norm_num) (price_pos hc)) (Nat.cast_pos.mpr h)

theorem defect_nonneg (hc : Short c) : 0 ≤ defect hc :=
  mul_nonneg (localError_nonneg hc) (chargeCost_nonneg _)

theorem total_comparison (hc : Short c) (hN : 0 < N) {U : SpaceTime M T}
    (h : Axial.Regular δ (Grid.lift U)) (hn : 0 ≤ δ) (hd : Axial.logCost * δ ≤ 1/2) :
    W U ≤ directCost c * totalPower N c U + defect hc * δ^2 * W U := by
  have hh := sum_le_sum (s := univ) fun z : Point M T =>
    fun _ => cell_assignment hc hN h hn hd (Grid.site z)
  rw [sum_add_distrib,← mul_sum,← mul_sum,neighbor_total] at hh
  have he := charge_total (reserve_pos hc) (Grid.repeats U)
  refine (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he
    (mul_nonneg (localError_nonneg hc) (sq_nonneg _))))).trans_eq ?_
  change _ + localError hc * δ^2 * (chargeCost (reserve c) * W U) = _
  unfold directCost defect
  ring

end KS.SlabTime
