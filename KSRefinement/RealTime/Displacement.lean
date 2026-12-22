import KSRefinement.RealTime.Positivity

/-!
# Displacing a two-point function in the closed strip

The two signs of an energy transfer give the same bound by detailed
balance. Cauchy–Schwarz uses the positive deficit of just the first loop.
-/
noncomputable section
namespace KS.RealTime.Ensemble
open Real Set Filter
variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Ensemble α E)
  (a b : α) {u : ℝ} {z : ℂ} {p : ℕ × ℕ}

private theorem difference (hu : 0 ≤ u) (hz : 0 ≤ z.re) (hp : 0 < M.jump p) :
    ‖M.term a b (z+u) p - M.term a b z p‖ ≤
      (1-exp (-u*M.jump p)) * (‖M.amplitude a p‖ * ‖M.amplitude b p‖) := by
  have he : M.term a b z p - M.term a b (z+u) p =
      (↑(1-exp (-u*M.jump p)):ℂ) * M.term a b z p := by
    rw [term,term,phase_add,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,
      Complex.ofReal_mul,Complex.ofReal_neg]
    unfold phase
    ring
  have h : 0 ≤ 1-exp (-u*M.jump p) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hp.le))
  rw [norm_sub_rev,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,norm_term]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hp.le))) h

private theorem first_factor (hu : u ∈ Icc 0 (M.β/2)) (hp : 0 < M.jump p) :
    (1-exp (-u*M.jump p)) * ‖M.amplitude a p‖ ≤ √(M.opening a u p) := by
  have h₀ : 0 ≤ 1-exp (-u*M.jump p) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1) hp.le))
  have h₁ : 1-exp (-u*M.jump p) ≤ 1-exp (-(M.β-u)*M.jump p) :=
    sub_le_sub_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hu.2]) hp.le)) _
  rw [opening,ite_eq_left hp,mass]
  refine (Real.le_sqrt_of_sq_le ?_)
  rw [mul_pow,sq (1-_)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ h₀)
    (sq_nonneg _)).trans_eq (by ring)

private theorem paired_bound (hu : u ∈ Icc 0 (M.β/2)) (hz : z.re ∈ Icc 0 (M.β-u))
    (p : ℕ × ℕ) :
    ‖M.paired (fun q => M.term a b (z+u) q - M.term a b z q) p‖ ≤
      2*(√(M.opening a u p)*‖M.amplitude b p‖) := by
  unfold paired
  split
  · next hp =>
      dsimp only
      have h := M.difference a b hu.1 hz.1 hp
      have h' := M.difference b a hu.1 (z := M.β-(z+u))
        (by simp only [Complex.sub_re,Complex.ofReal_re,Complex.add_re]; linarith [hz.2]) hp
      rw [show (M.β:ℂ)-(z+u)+u = M.β-z by ring,norm_sub_rev,
        mul_comm ‖M.amplitude b p‖] at h'
      rw [M.balance,M.balance,two_mul]
      refine (norm_add_le _ _).trans ((add_le_add h h').trans ?_)
      rw [← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (M.first_factor a hu hp) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (M.first_factor a hu hp) (norm_nonneg _))
  rw [norm_zero]
  positivity

/-- Equation (8), uniform in imaginary time and valid at both boundary lines. -/
theorem displacement (hu : u ∈ Icc 0 (M.β/2)) (hz : z.re ∈ Icc 0 (M.β-u)) :
    ‖M.twoPoint a b (z+u) - M.twoPoint a b z‖ ≤ 2*√(M.deficit a u) := by
  have hu' : u ∈ Icc 0 M.β := ⟨hu.1,by linarith [hu.1,hu.2]⟩
  have hz' : (z+u).re ∈ Icc 0 M.β := by
    rw [Complex.add_re,Complex.ofReal_re]
    exact ⟨add_nonneg hz.1 hu.1,by linarith [hz.2]⟩
  have hs := M.paired_difference a b hz' (w := z) ⟨hz.1,by linarith [hz.2,hu.1]⟩
  refine le_of_tendsto hs.norm (Eventually.of_forall fun s => ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun p _ => M.paired_bound a b hu hz p)).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_) zero_le_two
  simp_rw [Real.sq_sqrt (M.opening_nonneg a hu' _)]
  obtain ⟨ha,_⟩ := M.spectral_deficit a hu'
  obtain ⟨hb,ht⟩ := M.mass_unit b
  have hx := ha.summable.sum_le_tsum s (fun i _ => M.opening_nonneg a hu' i)
  have hy := hb.sum_le_tsum s (fun _ _ => sq_nonneg _)
  rw [ha.tsum_eq] at hx
  exact (mul_le_of_le_one_right (sqrt_nonneg _) (sqrt_le_one.mpr (hy.trans ht))).trans
    (sqrt_le_sqrt hx)

end KS.RealTime.Ensemble
