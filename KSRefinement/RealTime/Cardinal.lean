import KSRefinement.RealTime.Nodes

/-!
# Bounds for the cardinal polynomials of the rounded nodes

For a fixed node each integer distance occurs at most twice. The
factorial denominator in each direction gives exponential growth in N.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Finset Metric
variable {N : ℕ} {r δ : ℝ}

private def slot (i j : Fin N) : Bool × ℕ :=
  if i.val < j.val then (true,j.val-i.val-1) else (false,i.val-j.val-1)

private theorem slot_inj (i : Fin N) : Set.InjOn (slot i) ↑(univ.erase i) := by
  intro j hj k hk h
  have hj' := (mem_erase.mp hj).1
  have hk' := (mem_erase.mp hk).1
  unfold slot at h
  split at h <;> split at h <;> simp at h <;> omega

private theorem slot_val (i j : Fin N) (h : j ≠ i) :
    (↑((slot i j).2+1:ℕ):ℝ) = |(j.val:ℝ)-i.val| := by
  unfold slot
  split
  · next hi =>
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.le)),← Nat.cast_sub hi.le]
      dsimp only
      congr 1
      omega
  · next hi =>
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_not_gt hi))),
        ← Nat.cast_sub (le_of_not_gt hi)]
      dsimp only
      congr 1
      omega

private theorem direction (N : ℕ) :
    (∏ k ∈ range N, 18*(N:ℝ) / ↑(k+1:ℕ)) ≤ exp (18*N) := by
  rw [prod_div_distrib,prod_const,card_range,← Nat.cast_prod,prod_range_add_one_eq_factorial]
  exact pow_div_factorial_le_exp _ (by positivity) _

private theorem both_directions (i : Fin N) :
    (∏ j ∈ univ.erase i, 18*(N:ℝ) / |(j.val:ℝ)-i.val|) ≤ exp (36*N) := by
  let f := fun p : Bool × ℕ => 18*(N:ℝ) / ↑(p.2+1:ℕ)
  let U := (univ : Finset Bool) ×ˢ range N
  have sub : (univ.erase i).image (slot i) ⊆ U := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    refine mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩
    unfold slot
    split <;> dsimp <;> omega
  calc
    _ = ∏ p ∈ (univ.erase i).image (slot i), f p := by
      rw [prod_image (slot_inj i)]
      exact prod_congr rfl fun j hj => by rw [← slot_val i j (mem_erase.mp hj).1]
    _ ≤ ∏ p ∈ U, f p := by
      refine prod_le_prod_of_subset_of_one_le₀ sub (fun _ _ => by unfold f; positivity) ?_
      intro p hp _
      have hk : (↑(p.2+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr (mem_range.mp (mem_product.mp hp).2)
      exact (one_le_div (by positivity : (0:ℝ) < ↑(p.2+1:ℕ))).mpr (by linarith)
    _ ≤ _ := by
      rw [prod_product,Fintype.prod_bool,show 36*(N:ℝ) = 18*N+18*N by ring,exp_add]
      exact mul_le_mul (direction N) (direction N) (prod_nonneg (fun _ _ => by positivity))
        (exp_pos _).le

namespace Nodes
variable (X : Nodes r δ N)

def cardinal (i : Fin N) (z : ℂ) :=
  ∏ j ∈ univ.erase i, (z-X.point j)/(X.point i-X.point j)

theorem cardinal_self (hr : 0 < r) (i : Fin N) : X.cardinal i (X.point i) = 1 := by
  apply prod_eq_one
  intro j hj
  exact div_self (sub_ne_zero.mpr ((X.injective hr).ne (mem_erase.mp hj).1.symm))

theorem cardinal_other {i j : Fin N} (h : i ≠ j) : X.cardinal i (X.point j) = 0 :=
  prod_eq_zero (mem_erase.mpr ⟨h.symm,mem_univ j⟩) (by simp)

theorem cardinal_le (hr : 0 < r) (i : Fin N) {z : ℂ}
    (hz : dist z (↑(16*r:ℝ):ℂ) ≤ 15*r) : ‖X.cardinal i z‖ ≤ exp (36*N) := by
  rw [cardinal,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_).trans (both_directions i)
  intro j hj
  have he := (mem_erase.mp hj).1
  have hpos : 0 < |(j.val:ℝ)-i.val| := abs_pos.mpr (sub_ne_zero.mpr
    (fun h => he (Fin.ext (Nat.cast_injective h))))
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr ((X.injective hr).ne he.symm))
  have hu : ‖z-X.point j‖ ≤ 21*r := by
    rw [← dist_eq_norm_sub,show 21*r = 15*r+6*r by ring]
    exact (dist_triangle_right ..).trans (add_le_add hz (X.near j))
  rw [norm_div,div_le_div_iff₀ hd hpos]
  linarith only [X.separation i j,mul_le_mul_of_nonneg_right hu hpos.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hd.le]

def polynomial (f : ℂ → ℂ) (z : ℂ) := ∑ i, X.cardinal i z * f (X.point i)

theorem polynomial_value (hr : 0 < r) (f : ℂ → ℂ) (i : Fin N) :
    X.polynomial f (X.point i) = f (X.point i) := by
  rw [polynomial,sum_eq_single i,cardinal_self X hr,one_mul]
  · intro j _ h
    rw [X.cardinal_other h,zero_mul]
  simp

theorem polynomial_le (hr : 0 < r) {f : ℂ → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ i, ‖f (X.point i)‖ ≤ M*exp (-(38*N))) {z : ℂ}
    (hz : dist z (↑(16*r:ℝ):ℂ) ≤ 15*r) : ‖X.polynomial f z‖ ≤ M*exp (-N) := by
  have hn : (N:ℝ) ≤ exp N := by linarith [add_one_le_exp (N:ℝ)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => exp (36*N) * (M*exp (-(38*N))))
    (fun i _ => ?_)).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul (X.cardinal_le hr i hz) (hf i) (norm_nonneg _) (exp_pos _).le
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [mul_left_comm (exp (36*N)) M,mul_left_comm _ M,← exp_add,← exp_add]
  ring_nf

end Nodes
end KS.RealTime.Sampling
