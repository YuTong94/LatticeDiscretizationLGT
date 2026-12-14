import KSRefinement.GroupEquations
import KSRefinement.WilsonVariation

/-!
# The two-to-one comparison of lattice symbols

The long difference is the average of the two short differences.
The scalar tent controls frequency folding even when one of the long
differences vanishes. None of the estimates divides by a frequency.
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real

variable {N : ℕ} {c : ℝ}

def box (θ : Momentum) (m : Alias N) (l : Alias 2) (i : Dir) :=
  Tent.box 2 (Tent.shifted (middle θ m) l i)

def vertex (θ : Momentum) (m : Alias N) (l : Alias 2) :=
  Tent.vertex 2 (Tent.shifted (middle θ m) l)

def link (θ : Momentum) (m : Alias N) (l : Alias 2) (i : Dir) :=
  Tent.link 2 (Tent.shifted (middle θ m) l) i

variable (θ : Momentum) (m : Alias N) (l : Alias 2)

theorem box_le (i : Dir) : ‖box θ m l i‖ ≤ 1 := Tent.box_norm_le (by decide) _

theorem vertex_le : vertex θ m l ≤ 1 := Tent.vertex_le (by decide) _

theorem vertex_nonneg : 0 ≤ vertex θ m l := Tent.vertex_nonneg _ _

theorem vertex_sum : ∑ t : Alias 2, vertex θ m t = 1 :=
  Tent.vertex_alias_sum (by decide) _

theorem vertex_box (i : Dir) : vertex θ m l ≤ ‖box θ m l i‖ :=
  (vertex_coordinate (by decide : 0 < 2) _ i).trans (by
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) (box_le θ m l i))

theorem link_le (i : Dir) : ‖link θ m l i‖ ≤ 1 :=
  (Tent.link_le (by decide : 0 < 2) _ i).trans (vertex_le θ m l)

theorem frequency (hN : 0 < N) (i : Dir) :
    q θ m i = box θ m l i * q θ (join m l) i := by
  rw [q_join (by decide) hN,mul_left_comm,box,q,q,
    Tent.box_difference (by decide),Tent.shifted,Tent.shifted,phase_alias]
  rfl

theorem q_le (i : Dir) : ‖q θ m i‖ ≤ bump θ m :=
  (axis_le θ m i).trans (le_add_of_nonneg_left zero_le_one)

theorem coarse_le (hN : 0 < N) : bump θ m ≤ bump θ (join m l) := by
  refine add_le_add le_rfl (sqrt_le_sqrt ?_)
  change (∑ i, ‖q θ m i‖^2) ≤ ∑ i, ‖q θ (join m l) i‖^2
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [frequency θ m l hN,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (box_le θ m l i)

theorem fine_le (hN : 0 < N) : vertex θ m l * bump θ (join m l) ≤ bump θ m := by
  rw [bump,bump,mul_add,mul_one]
  apply add_le_add (vertex_le θ m l)
  have hv := vertex_nonneg θ m l
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt (lambda_nonneg _ _)]
  change _ * (∑ i, ‖q θ (join m l) i‖^2) ≤ ∑ i, ‖q θ m i‖^2
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [frequency θ m l hN,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv (vertex_box θ m l i) _) (sq_nonneg _)

theorem box_error (hN : 0 < N) (i : Dir) :
    N * ‖box θ m l i - 1‖ ≤ bump θ (join m l) := by
  refine le_trans ?_ (q_le θ (join m l) i)
  rw [q_join (by decide) hN,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : box θ m l i - 1 = q (middle θ m) l i / 4 := by
    norm_num [box,Tent.box,q,sum_range_succ]
    ring
  rw [he,norm_div]
  exact div_le_self (norm_nonneg _) (by norm_num)

theorem q_error (hN : 0 < N) (i : Dir) :
    N * ‖q θ m i - q θ (join m l) i‖ ≤ bump θ (join m l)^2 := by
  rw [frequency θ m l hN,← sub_one_mul,norm_mul,← mul_assoc,sq]
  exact mul_le_mul (box_error θ m l hN i) (q_le _ _ _) (norm_nonneg _) (bump_pos _ _).le

theorem weight_error (hc : 0 < c) (hN : 0 < N) (i j : Dir) :
    N * |Slab.faceWeight c θ (m,i,j) - Slab.faceWeight c θ (join m l,i,j)| ≤
      2 * Slab.consistency c * bump θ (join m l) := by
  have ht (k : ℕ) (a : Alias k) (hk : N ≤ k) (ha : bump θ a ≤ bump θ (join m l)) :
      N * |Slab.faceWeight c θ (a,i,j) - Slab.wilson c i j| ≤
        Slab.consistency c * bump θ (join m l) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (abs_nonneg _)).trans
      ((Slab.weight_error hc θ a i j).trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left zero_le_one).trans ha) (Slab.consistency_pos hc).le))
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (Slab.wilson c i j) _) (Nat.cast_nonneg N)).trans ?_
  rw [mul_add,abs_sub_comm (Slab.wilson c i j)]
  exact (add_le_add (ht N m le_rfl (coarse_le θ m l hN))
    (ht (2*N) (join m l) (by omega) le_rfl)).trans_eq (by ring)

end KS.Dyadic
