import KSRefinement.ContourMean

/-!
# Uniqueness on a single momentum circle

Use the Fourier theorem on ℝ/(2πℤ). A function with zero coefficients
has a summable coefficient sequence automatically.
-/

noncomputable section
namespace KS.Brillouin
open Real MeasureTheory

def tone (j : ℤ) (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I) ^ j

@[simp] theorem tone_norm (j : ℤ) (t : ℝ) : ‖tone j t‖ = 1 := by
  simp [tone,norm_zpow,Complex.norm_exp_ofReal_mul_I]

@[fun_prop] theorem tone_continuous (j : ℤ) : Continuous (tone j) := by
  unfold tone
  simp only [← Complex.exp_intCast_mul]
  fun_prop

theorem tone_add (j : ℤ) (s t : ℝ) : tone j (s+t) = tone j s * tone j t := by
  simp only [tone,Complex.ofReal_add,add_mul,Complex.exp_add,mul_zpow]

theorem tone_periodic (j : ℤ) : Function.Periodic (tone j) (2*π) := by
  intro t
  rw [tone_add]
  simp [tone,Complex.exp_two_pi_mul_I]

theorem mean_one : mean (fun _ => 1) = 1 := by
  have hp : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mean,intervalIntegral.integral_const,sub_neg_eq_add,← two_mul,Complex.real_smul,
    mul_one,inv_mul_cancel₀ hp]

theorem mean_tone (j : ℤ) : mean (tone j) = if j = 0 then 1 else 0 := by
  split_ifs with h
  · simpa [h,tone] using! mean_one
  let F := fun z : ℂ => Complex.exp (z * Complex.I) ^ j
  have hp (z : ℂ) : F (z + 2*(π:ℂ)) = F z := by
    simp [F,add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I]
  have hd : Differentiable ℂ F :=
    (differentiable_id.mul_const _).cexp.zpow (Or.inl fun _ => Complex.exp_ne_zero _)
  have hs := shift (F := F) (show |(1:ℝ)| < 2 by norm_num) (fun z _ => hd z) hp
  have hl (t : ℝ) : F (line t 1) = Complex.exp (-(j:ℂ)) * tone j t := by
    unfold F tone
    rw [← Complex.exp_intCast_mul,← Complex.exp_intCast_mul,← Complex.exp_add]
    simp only [line,Complex.ofReal_one,one_mul,add_mul,Complex.I_mul_I]
    congr 1; ring
  simp only [hl,mean_const_mul] at hs
  change mean (tone j) = Complex.exp (-(j:ℂ)) * mean (tone j) at hs
  have hn : Complex.exp (-(j:ℂ)) ≠ 1 := by
    rw [← Complex.ofReal_intCast,← Complex.ofReal_neg,← Complex.ofReal_exp]
    exact fun he => h (by simpa using Complex.ofReal_injective (he.trans Complex.ofReal_one.symm))
  exact (mul_eq_zero.mp (show (Complex.exp (-(j:ℂ)) - 1) * mean (tone j) = 0 by
    rw [sub_mul,one_mul,← hs,sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem one_unique {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (h : ∀ j, mean (fun x => tone j x * f x) = 0) (t : ℝ) : f t = 0 := by
  let : Fact (0 < 2*π) := ⟨by positivity⟩
  let g : C(AddCircle (2*π), ℂ) :=
    ⟨hp.lift,(QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hf⟩
  have hg (x : ℝ) : g x = f x := hp.lift_coe x
  have he (j : ℤ) (x : ℝ) : AddCircle.fourier j (x:AddCircle (2*π)) = tone j x := by
    rw [AddCircle.fourier_coe_apply,tone,← Complex.exp_intCast_mul]
    have hh : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    push_cast
    congr 1
    field_simp
  have hz : AddCircle.fourierCoeff g = 0 := by
    funext j
    rw [AddCircle.fourierCoeff_eq_intervalIntegral g j (-π),show -π + 2 * π = π by ring]
    simp only [he,hg,smul_eq_mul,Complex.real_smul,one_div,Complex.ofReal_inv,Pi.zero_apply]
    exact h (-j)
  have hs := AddCircle.hasSum_fourier_series_apply_of_summable
    (f := g) (by rw [hz]; exact summable_zero) (t:AddCircle (2*π))
  rw [hz,hg] at hs
  exact hs.unique (by simpa only [Pi.zero_apply,zero_smul] using (hasSum_zero (α := ℂ) (β := ℤ)))

end KS.Brillouin
