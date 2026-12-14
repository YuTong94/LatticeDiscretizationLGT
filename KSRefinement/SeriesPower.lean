import KSRefinement.ShellSeries

/-!
# Finite sums and multiplication by powers of the variance
-/
noncomputable section
namespace KS.Shell.Approx
open Set Finset
open scoped NNReal

variable {k : ℕ} {C : ℝ} {f : Test}

theorem sum {I : Type} {F : I → Test} {B : I → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, Approx k (B i) (F i)) :
    Approx k (∑ i ∈ s, B i) (fun u t => ∑ i ∈ s, F i u t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (k := k) (z := 0) (C := 0) (by simp))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

def promote (a : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | j+1 => a j

theorem promote_value (a : ℕ → ℝ → ℝ) (k : ℕ) (u : ℝ) (t : ℝ≥0) :
    partialSum (promote a) (k+1) u t = (t:ℝ) * partialSum a k u t := by
  simp only [partialSum, sum_range_succ', promote, mul_zero, add_zero, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

theorem increase (h : Approx k C f) :
    Approx (k+1) C (fun u t => (t:ℝ) * f u t) := by
  obtain ⟨hc,a,ha,hb,hr⟩ := h
  refine ⟨hc,promote a,?_,?_,fun u hu t ht ht' => ?_⟩
  · rintro (_|j)
    · exact continuous_const
    · exact ha j
  · rintro (_|j) u hu
    · simpa [promote] using hc
    · exact hb j u hu
  · rw [promote_value,← mul_sub,abs_mul,abs_of_nonneg (NNReal.coe_nonneg t),pow_succ',
      mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hr u hu t ht ht') (by positivity)

theorem truncate {n : ℕ} (h : Approx (n+1) C f) : Approx n (2*C) f := by
  obtain ⟨hc,a,ha,hb,hr⟩ := h
  refine ⟨by positivity,a,ha,fun j u hu => (hb j u hu).trans (by linarith),fun u hu t ht ht' => ?_⟩
  have he : f u t - partialSum a n u t =
      (f u t - partialSum a (n+1) u t) + (t:ℝ)^n * a n u := by
    rw [partialSum,partialSum,sum_range_succ]
    ring
  rw [he,two_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hr u hu t ht ht').trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) ht' (by omega)) hc
  · rw [abs_mul,abs_of_nonneg (pow_nonneg (NNReal.coe_nonneg t) n),mul_comm]
    exact mul_le_mul_of_nonneg_right (hb n u hu) (by positivity)

theorem power (h : Approx k C f) (j : ℕ) :
    Approx k (2^j*C) (fun u t => (t:ℝ)^j * f u t) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simpa only [pow_succ',mul_assoc] using ih.increase.truncate

end KS.Shell.Approx
