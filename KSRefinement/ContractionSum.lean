import KSRefinement.ContractionDecay

/-!
# Absolute summation and truncation of the connected coefficients

In each nonempty word the first coordinate is fixed to the prescribed
root. The remaining paired coordinates can be summed independently,
including repeated indices and paths that wrap around a period.
-/
noncomputable section
namespace KS.Shell
open Real Finset

variable {I X Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {z : Z} {θ η C G : ℝ} {n L : ℕ} {v : ℕ → Row I → ℝ}

namespace PairWord

theorem factor_le (q : ℕ) : |factor q| ≤ 1 := by
  simp only [factor,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_inv,
    abs_of_pos (by positivity : 0 < (q:ℝ)+1)]
  exact inv_le_one_of_one_le₀ (by simp)

def retained (p : I → Z) (z : Z) (R : ℝ) (w : PairWord I L n) :=
  ∀ a, dist z (p (w a).1) ≤ R

omit [Fintype I] [DecidableEq I] in
theorem outside {R : ℝ} {w : PairWord I L n} (hw : ¬retained p z R w) : R < reach p z w := by
  unfold retained at hw
  push_neg at hw
  obtain ⟨a,ha⟩ := hw
  exact ha.trans_le (single_le_sum (f := fun b => dist z (p (w b).1)) (fun _ _ => dist_nonneg)
    (mem_univ a))

omit [DecidableEq I] in
theorem reach_sum (hg : GrowthAt p η G) (hG : 0 ≤ G) (z : Z) (n L : ℕ) :
    ∑ w : PairWord I L n, exp (-η * reach p z w) ≤ ((L+1:ℝ)*G)^n := by
  induction n with
  | zero => simp [reach,Fintype.sum_unique]
  | succ n ih =>
    have hb : (∑ a : Contraction I L, exp (-η * dist z (p a.1))) ≤ (L+1:ℝ)*G := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_sum]
      exact mul_le_mul_of_nonneg_left (hg z) (by positivity)
    rw [sum_words,pow_succ]
    simp only [reach_snoc,mul_add,exp_add,← mul_sum,← sum_mul]
    exact mul_le_mul ih hb (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)

theorem term_estimate (h : VertexBound p θ C L v) (hc : 0 ≤ C) (hθ : 0 ≤ θ)
    {m : ℕ} (hm : m ∈ range L) (w : PairWord I L (n+1)) (hz : p (w 0).1 = z)
    (hn : n ≤ 3) (d : ℕ) (hη : 2*η ≤ rate θ 3) :
    exp (η * reach p z w) * |contribution v (v m) m w d| ≤
      cost C (n+1) * exp (-η * reach p z w) := by
  have hC := cost_nonneg hc (n+1)
  rw [contribution]
  split
  · rw [abs_mul]
    have he := (estimate (k := 0) h hc hθ hm w hz (by omega)).bound
    refine (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (factor_le _)).trans he) (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add,← add_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [hη.trans (rate_anti hθ hn)]) (reach_nonneg p z w))) hC
  · rw [abs_zero,mul_zero]
    positivity

end PairWord

open PairWord
open scoped Classical

variable [DecidableEq X] {anchor : I → X} {x : X}

def weightedSource (anchor : I → X) (p : I → Z) (z : Z) (v : ℕ → Row I → ℝ)
    (η : ℝ) (d : ℕ) (x : X) :=
  ∑ m ∈ range 5, ∑ n ∈ range 4, ∑ w : PairWord I 5 (n+1),
    if anchor (w 0).1 = x then
      exp (η * reach p z w) * |contribution v (v m) m w d| else 0

def pairCost (C G : ℝ) :=
  ∑ _m ∈ range 5, ∑ n ∈ range 4, cost C (n+1) * (6*G)^(n+1)

theorem pairCost_nonneg (hc : 0 ≤ C) (hG : 0 ≤ G) : 0 ≤ pairCost C G :=
  sum_nonneg fun _ _ => sum_nonneg fun n _ => mul_nonneg (cost_nonneg hc _) (by positivity)

theorem weighted_source (h : VertexBound p θ C 5 v) (hc : 0 ≤ C) (hθ : 0 ≤ θ)
    (hz : ∀ i, anchor i = x → p i = z) (hg : GrowthAt p η G) (hG : 0 ≤ G)
    (hη : 2*η ≤ rate θ 3) (d : ℕ) :
    weightedSource anchor p z v η d x ≤ pairCost C G := by
  refine sum_le_sum fun m hm => sum_le_sum fun n hn => ?_
  have hS := reach_sum hg hG z (n+1) 5
  norm_num only [Nat.cast_ofNat,show (5:ℝ)+1=6 by norm_num] at hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (cost_nonneg hc _))
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  split
  next he => exact term_estimate h hc hθ hm w (hz _ he) (by rw [mem_range] at hn; omega) d hη
  exact mul_nonneg (cost_nonneg hc _) (exp_pos _).le

def nearSource (anchor : I → X) (p : I → Z) (z : Z) (v : ℕ → Row I → ℝ)
    (R : ℝ) (d : ℕ) (x : X) :=
  ∑ m ∈ range 5, ∑ n ∈ range 4, ∑ w : PairWord I 5 (n+1),
    if anchor (w 0).1 = x ∧ retained p z R w then contribution v (v m) m w d else 0

theorem source_bound (anchor : I → X) (p : I → Z) (z : Z) (v : ℕ → Row I → ℝ)
    (hη : 0 ≤ η) (d : ℕ) (x : X) :
    |loopSource anchor v d x| ≤ weightedSource anchor p z v η d x := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)))
  split
  · exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (mul_nonneg hη (reach_nonneg ..)))
  exact abs_zero.le

theorem source_tail (anchor : I → X) (p : I → Z) (z : Z) (v : ℕ → Row I → ℝ)
    (hη : 0 ≤ η) (R : ℝ) (d : ℕ) (x : X) :
    |loopSource anchor v d x - nearSource anchor p z v R d x| ≤
      weightedSource anchor p z v η d x * exp (-η*R) := by
  unfold loopSource nearSource weightedSource
  simp only [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)))
  by_cases he : anchor (w 0).1 = x
  · simp only [he,if_true,true_and]
    split
    · rw [sub_self,abs_zero]
      positivity
    next hw =>
      rw [sub_zero,mul_right_comm,← exp_add]
      apply le_mul_of_one_le_left (abs_nonneg _) (one_le_exp _)
      rw [neg_mul,← sub_eq_add_neg,← mul_sub]
      exact mul_nonneg hη (sub_nonneg.mpr (outside hw).le)
  simp [he]

end KS.Shell
