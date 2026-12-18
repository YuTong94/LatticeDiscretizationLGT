import KSRefinement.RealTime.Transitions

/-!
# The closed two-point strip

The spectral series converges absolutely and uniformly on the entire
closed strip. Its bound follows from convexity between the two edges,
where detailed balance interchanges the operators.
-/
noncomputable section
namespace KS.RealTime.Ensemble
open Real ComplexConjugate Set
open scoped InnerProductSpace
variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Ensemble α E)
  (a b : α) {z : ℂ}

def twoPoint (z : ℂ) := ∑' p, M.term a b z p

theorem term_zero :
    Summable (fun p => ‖M.term a b 0 p‖) ∧ (∑' p, ‖M.term a b 0 p‖) ≤ 1 := by
  let : CompleteSpace E := M.H.b.repr.toIsometryEquiv.completeSpace
  have h := (M.term_initial a b).summable.norm
  obtain ⟨ha,ha'⟩ := M.mass_unit a
  obtain ⟨hb,hb'⟩ := M.mass_unit b
  refine ⟨h,?_⟩
  have hs := (h.mul_left 2).tsum_le_tsum (fun p => ?_) (ha.add hb)
  · rw [tsum_mul_left,ha.tsum_add hb] at hs
    linarith
  rw [norm_term,mass,mass,Complex.zero_re,neg_zero,zero_mul,exp_zero,one_mul]
  nlinarith [sq_nonneg (‖M.amplitude a p‖ - ‖M.amplitude b p‖)]

theorem term_beta :
    Summable (fun p => ‖M.term a b M.β p‖) ∧ (∑' p, ‖M.term a b M.β p‖) ≤ 1 := by
  have he (p : ℕ × ℕ) : M.term a b M.β p = M.term b a 0 p.swap := by
    rw [balance,sub_zero]
  simp_rw [he]
  let e := Equiv.prodComm ℕ ℕ
  have h := M.term_zero b a
  exact ⟨e.summable_iff.mpr h.1,(e.tsum_eq _).le.trans h.2⟩

theorem term_bound (p : ℕ × ℕ) (hz : z.re ∈ Icc 0 M.β) :
    ‖M.term a b z p‖ ≤ ‖M.term a b 0 p‖ + ‖M.term a b M.β p‖ := by
  rw [norm_term,norm_term,norm_term,← add_mul,Complex.ofReal_re,Complex.zero_re,
    neg_zero,zero_mul,exp_zero]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total 0 (M.jump p) with h|h
  · exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.1) h)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg hz.2) h)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem term_sum (hz : z.re ∈ Icc 0 M.β) : Summable (M.term a b z) :=
  Summable.of_norm_bounded ((M.term_zero a b).1.add (M.term_beta a b).1)
    (fun p => M.term_bound a b p hz)

theorem twoPoint_continuous :
    ContinuousOn (M.twoPoint a b) {w : ℂ | w.re ∈ Icc 0 M.β} := by
  exact continuousOn_tsum (f := fun p w => M.term a b w p)
    (fun p => by unfold term phase; fun_prop)
    ((M.term_zero a b).1.add (M.term_beta a b).1) (fun p _ h => M.term_bound a b p h)

theorem twoPoint_analytic :
    DifferentiableOn ℂ (M.twoPoint a b) {w : ℂ | w.re ∈ Ioo 0 M.β} := by
  exact Complex.differentiableOn_tsum_of_summable_norm (F := fun p w => M.term a b w p)
    ((M.term_zero a b).1.add (M.term_beta a b).1) (fun p => by unfold term phase; fun_prop)
    (isOpen_Ioo.preimage Complex.continuous_re)
    (fun p _ h => M.term_bound a b p (Ioo_subset_Icc_self h))

theorem twoPoint_unit (hz : z.re ∈ Icc 0 M.β) : ‖M.twoPoint a b z‖ ≤ 1 := by
  let q := z.re / M.β
  have hq := div_nonneg hz.1 M.pos.le
  have hr : 0 ≤ 1-q := sub_nonneg.mpr ((div_le_one M.pos).mpr hz.2)
  have hs : 1-q+q = 1 := sub_add_cancel ..
  obtain ⟨ha,ha'⟩ := M.term_zero a b
  obtain ⟨hb,hb'⟩ := M.term_beta a b
  have h := (M.term_sum a b hz).norm
  refine (norm_tsum_le_tsum_norm h).trans
    ((h.tsum_le_tsum (fun p => ?_) ((ha.mul_left (1-q)).add (hb.mul_left q))).trans ?_)
  · have he := convexOn_exp.2 (mem_univ 0) (mem_univ (-M.β*M.jump p)) hr hq hs
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
      ← mul_assoc,mul_neg,div_mul_cancel₀ _ M.pos.ne'] at he
    rw [norm_term,norm_term,norm_term,Complex.ofReal_re,Complex.zero_re,neg_zero,zero_mul,
      ← mul_assoc (1-q),← mul_assoc q,← add_mul]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  rw [(ha.mul_left _).tsum_add (hb.mul_left _),tsum_mul_left,tsum_mul_left]
  exact (add_le_add (mul_le_of_le_one_right hr ha') (mul_le_of_le_one_right hq hb')).trans hs.le

theorem twoPoint_swap (z : ℂ) : M.twoPoint a b z = M.twoPoint b a (M.β-z) := by
  rw [twoPoint,← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr (M.balance a b z)

theorem twoPoint_real [CompleteSpace E] (t s : ℝ) :
    M.twoPoint a b (imaginary (t-s)) = M.system.correlation [(a,t),(b,s)] := by
  rw [System.correlation_gaps,System.gapVector,System.gapVector,← M.system.symmetric,
    ← M.system.L.b.tsum_inner_mul_inner]
  apply tsum_congr
  intro p
  rw [M.system.L.U_acts _ _ p,term,M.amplitude_eq,M.amplitude_eq,inner_conj_symm]
  change phase _ (M.jump p) * (_ * _) = _ * (phase _ (M.jump p) * _)
  ring

end KS.RealTime.Ensemble
