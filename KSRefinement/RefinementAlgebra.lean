import KSRefinement.PhysicalCorrelations

/-!
# Finite sums and products with the refinement rate

Keeping the limit explicit lets us identify the continuum values
of connected correlations directly from the individual moments.
-/
noncomputable section
namespace KS
open Filter Topology Real Finset
open scoped Classical
variable {N : ℕ} {F G : ℕ → ℝ} {v w L a₀ : ℝ}

structure HasRefinementLimit (N : ℕ) (F : ℕ → ℝ) (v : ℝ) : Prop where
  tendsto : Tendsto F atTop (𝓝 v)
  rate : ∃ C c, Conclusion N F C c

namespace HasRefinementLimit

theorem refinement (h : HasRefinementLimit N F v) [NeZero N]
    (hL : 0 < L) (ha : 0 < a₀) (hN : L/a₀ = (N:ℝ)) :
    RefinementBound F L a₀ := by
  obtain ⟨_,_,hh⟩ := h.rate
  exact hh.refinement hL ha hN

theorem bound (h : HasRefinementLimit N F v) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, |F n| ≤ B := by
  obtain ⟨B,hB⟩ := h.tendsto.abs.bddAbove_range
  exact ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),
    fun n => (hB (Set.mem_range_self n)).trans (le_max_right ..)⟩

theorem const (N : ℕ) (v : ℝ) : HasRefinementLimit N (fun _ => v) v := by
  refine ⟨tendsto_const_nhds,1,1,PairBound.finish ?_ zero_lt_one zero_lt_one⟩
  exact Eventually.of_forall fun _ _ _ => by
    rw [sub_self,abs_zero,one_mul]
    exact (exp_pos _).le

private theorem combine {H : ℕ → ℝ} {x A B : ℝ}
    (f : HasRefinementLimit N F v) (g : HasRefinementLimit N G w)
    (ht : Tendsto H atTop (𝓝 x)) (ha : 0 < A) (hb : 0 < B)
    (he : ∀ n m, |H n-H m| ≤ A*|F n-F m| + B*|G n-G m|) :
    HasRefinementLimit N H x := by
  obtain ⟨C,c,h⟩ := f.rate
  obtain ⟨D,d,k⟩ := g.rate
  refine ⟨ht,A*C+B*D,min c d,PairBound.finish ?_
    (add_pos (mul_pos ha h.C_pos) (mul_pos hb k.C_pos)) (lt_min h.c_pos k.c_pos)⟩
  filter_upwards [h.comparison,k.comparison,(level_top N).eventually
    (eventually_ge_atTop 0)] with n hf hg hn m hm
  rw [add_mul,mul_assoc,mul_assoc]
  exact (he n m).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((hf m hm).trans (mul_le_mul_of_nonneg_left
      (modulus_anti hn (min_le_left c d)) h.C_pos.le)) ha.le)
    (mul_le_mul_of_nonneg_left ((hg m hm).trans (mul_le_mul_of_nonneg_left
      (modulus_anti hn (min_le_right c d)) k.C_pos.le)) hb.le))

theorem add (f : HasRefinementLimit N F v) (g : HasRefinementLimit N G w) :
    HasRefinementLimit N (fun n => F n+G n) (v+w) := by
  refine combine f g (f.tendsto.add g.tendsto) zero_lt_one zero_lt_one ?_
  intro n m
  rw [add_sub_add_comm,one_mul,one_mul]
  exact abs_add_le ..

theorem mul (f : HasRefinementLimit N F v) (g : HasRefinementLimit N G w) :
    HasRefinementLimit N (fun n => F n*G n) (v*w) := by
  obtain ⟨A,ha,fa⟩ := f.bound
  obtain ⟨B,hb,gb⟩ := g.bound
  refine combine f g (f.tendsto.mul g.tendsto) hb ha ?_
  intro n m
  rw [show F n*G n-F m*G m = G n*(F n-F m)+F m*(G n-G m) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (gb n) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (fa m) (abs_nonneg _))


variable {ι : Type*} {Y : ι → ℕ → ℝ} {y : ι → ℝ}

theorem sum (s : Finset ι) (h : ∀ i ∈ s, HasRefinementLimit N (Y i) (y i)) :
    HasRefinementLimit N (fun n => ∑ i ∈ s, Y i n) (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact const _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem prod (s : Finset ι) (h : ∀ i ∈ s, HasRefinementLimit N (Y i) (y i)) :
    HasRefinementLimit N (fun n => ∏ i ∈ s, Y i n) (∏ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact const _ _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

end HasRefinementLimit
end KS
