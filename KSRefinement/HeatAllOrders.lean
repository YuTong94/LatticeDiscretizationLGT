import KSRefinement.HeatProfile

/-!
# A logarithmic kernel bound with a separate exponential term

The replacement of a single link costs at most half the exponent on
the collar. No smallness of the product of this cost with the number of
links is used. Time is physical in this file.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real Set
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r δ A C D k p : ℝ} {hG : 0 < G}

private theorem repair_price (hg : 0 < G) (ha : 0 < a) (ht : 0 < t) (hs : s ∈ Ioo 0 t)
    (hA : 0 ≤ A) (hd : 0 < δ) (hw : 16*t^2 ≤ δ*a^2) :
    exp ((t-s)*(16/(G*a^2))) * (A * exp (-(2*δ)/(G*s))) ≤ A * exp (-δ/(G*t)) := by
  have hs' := hs.1
  have he : (t-s)*(16/(G*a^2)) ≤ δ/(G*t) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hw hg.le,show 0 ≤ s*t*G by positivity]
  have hh : -(2*δ)/(G*s) ≤ -(2*δ)/(G*t) := by
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hs.2.le hg.le)
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((add_le_add he hh).trans_eq (by ring))) hA

private theorem log_of_comparison (hk : 0 < k)
    (h : exp (-D) * p ≤ k ∧ k ≤ exp D * p) :
    0 < p ∧ |log (k/p)| ≤ D := by
  have hp : 0 < p := pos_of_mul_pos_right (hk.trans_le h.2) (exp_pos _).le
  exact ⟨hp,abs_le.mpr ⟨(le_log_iff_exp_le (div_pos hk hp)).mpr
    ((le_div_iff₀ hp).mpr h.1), (log_le_iff_le_exp (div_pos hk hp)).mpr
    ((div_le_iff₀ hp).mpr h.2)⟩⟩

/-- The interior contribution is the exact bound in the hypothesis.
The other term is the price of a single repair, multiplied by the time
and the number of links. -/
theorem Family.log_comparison (B : Family N hG a) {U V : Config N}
    (ha : 0 < a) (ht : 0 < t) (hA : 0 ≤ A) (hd : 0 < δ)
    (hw : 16*t^2 ≤ δ*a^2) (hr : 2*(G*t) ≤ r)
    (H : Approximation G a t U V p C A δ r) :
    0 < p ∧ |log (B.k t U V / p)| ≤
      (Micro.edges N:ℝ) * (t*(C*G*(G*t)^4) + 2*t*A*exp (-δ/(G*t))) := by
  let L := C * G * (G*t)^4 + 2 * (A * exp (-δ/(G*t)))
  have h : exp (-(t*((Micro.edges N:ℝ)*L))) * (H.F t U).re ≤ B.k t U V ∧
      B.k t U V ≤ exp (t*((Micro.edges N:ℝ)*L)) * (H.F t U).re := by
    refine B.compare_parametrix ht H.initial H.continuous H.positive ?_
    intro s hs
    obtain ⟨d,v,hdv,hv,he⟩ := H.residual s hs
    exact ⟨d,v,_,_,_,hdv,hv,mul_nonneg hA (exp_pos _).le,
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_self t hs.1.le) hG.le) (by norm_num : (0:ℝ) ≤ 2)).trans hr,he,
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (repair_price hG ha ht hs hA hd hw) (by norm_num))⟩
  rw [H.terminal] at h
  obtain ⟨hp,hl⟩ := log_of_comparison (B.strict ht U V) h
  exact ⟨hp,hl.trans_eq (by unfold L; ring)⟩

end KS.Hamiltonian.Poly
