import KSRefinement.BinaryRemainder

/-!
# Logarithmic error of a grouped centered block

The constants depend on the group length. The hypothesis involves
only links at the fine sites in the dependency box of the output.
-/
noncomputable section
namespace KS.Binary
open Cover Axial Finset

variable {U : Links} {L : ℝ}

theorem grouped_gap (h : ∀ e, gap (U e) ≤ L) (k : ℕ) (e : Edge) :
    gap (centered^[k] U e) ≤ 28^k * L := by
  induction k generalizing e with
  | zero => simpa using h e
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (centered_error ih 0 e).length

theorem linear_stability {f g : Edge → ℝ} {D : ℝ} (h : ∀ e, |f e - g e| ≤ D)
    (e : Edge) : |2*Block.block 2 f e - 2*Block.block 2 g e| ≤ 2*D := by
  rw [← mul_sub,abs_mul,abs_of_pos zero_lt_two,← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [Block.block,Block.block,← Block.mean_sub]
  exact Block.mean_norm (by decide) fun s => by rw [Real.norm_eq_abs]; exact h _

theorem grouped_error (h : ∀ e, gap (U e) ≤ L) (k : ℕ) (i : Fin 3) (e : Edge) :
    |logs (centered^[k] U) i e - (2:ℝ)^k * Block.block (2^k) (logs U i) e| ≤
      8 * Axial.logCost * (28^k * L)^2 := by
  have hp := Axial.logCost_pos
  induction k generalizing e with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,one_mul,pow_zero,identity_block,sub_self,abs_zero]
    positivity
  | succ k ih =>
    let V := centered^[k] U
    have ha : |logs (centered V) i e - 2 * Block.block 2 (logs V i) e| ≤
        4 * Axial.logCost * (28*(28^k * L))^2 := by
      rw [abs_sub_comm]
      exact (centered_error (grouped_gap h k) i e).log_bound
    have hb := linear_stability (f := logs V i)
      (g := fun d => (2:ℝ)^k * Block.block (2^k) (logs U i) d) ih e
    simp_rw [mul_comm ((2:ℝ)^k)] at hb
    rw [Block.block_mul] at hb
    rw [Function.iterate_succ_apply',pow_succ' (2:ℕ),nested,pow_succ' (2:ℝ),
      mul_assoc,mul_comm ((2:ℝ)^k),pow_succ' (28:ℝ)]
    refine (abs_sub_le _ _ _).trans ((add_le_add ha hb).trans ?_)
    linarith only [mul_nonneg hp.le (sq_nonneg (28^k * L))]

theorem sample_reach {M : ℕ} (e : Edge) (s : Block.Sample M) :
    size ((Block.sample e s).1 - M • e.1) ≤ 3*(M-1) := by
  simp only [Block.sample,add_sub_cancel_left]
  apply Finset.sup_le
  intro i _
  have h₁ := (s.1 i).isLt
  have h₂ := (s.2.1 i).isLt
  have h₃ := s.2.2.isLt
  simp only [Block.offset,Pi.add_apply,anchor,Pi.neg_apply,Pi.single_apply]
  split <;> omega

theorem grouped_local (k : ℕ) (i : Fin 3) (e : Edge)
    (hL : 0 ≤ L) (h : ∀ a : Edge, size (a.1 - (2^k:ℕ) • e.1) ≤ 3*(2^k-1) → gap (U a) ≤ L) :
    |logs (centered^[k] U) i e - (2:ℝ)^k * Block.block (2^k) (logs U i) e| ≤
      8 * Axial.logCost * (28^k * L)^2 := by
  let V : Links := fun a => if size (a.1 - (2^k:ℕ) • e.1) ≤ 3*(2^k-1) then U a else 1
  have hv (a) : gap (V a) ≤ L := by
    unfold V
    split
    · exact h _ ‹_›
    rwa [gap_one]
  have he (a : Edge) (ha : size (a.1 - (2^k:ℕ) • e.1) ≤ 3*(2^k-1)) : U a = V a :=
    (ite_eq_left ha).symm
  have hc : centered^[k] U e = centered^[k] V e := iterate_reach centered_reach k e U V he
  have hb : Block.block (2^k) (logs U i) e = Block.block (2^k) (logs V i) e :=
    congrArg (Block.mean (2^k)) (funext fun s => congrArg (fun p : Wilson.SU2 => component i p)
      (he _ (sample_reach e s)))
  rw [hb,logs,hc]
  exact grouped_error hv k i e

end KS.Binary
