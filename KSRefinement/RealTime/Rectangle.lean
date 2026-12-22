import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Quantitative continuation of a scalar correlation

Apply the maximum modulus principle to an analytic exponential multiplier.
A rectangle translated by half the regulator avoids all boundary regularity
requirements for the open strip. Both signs of the imaginary time are allowed.
-/
noncomputable section
namespace KS.RealTime
open Real Set Metric

def strip (D : ℝ) := {z : ℂ | 0 < z.re ∧ z.re < 2*D}

def barrier (k a R s : ℝ) (z : ℂ) :=
  -(s:ℂ) * Complex.I * Complex.cos (k * (z - a - (s*R:ℝ)*Complex.I))

private theorem barrier_re {s : ℝ} (hs : s = 1 ∨ s = -1) (k a R : ℝ) (z : ℂ) :
    (barrier k a R s z).re = sin (k*(z.re-a)) * sinh (k*(R-s*z.im)) := by
  unfold barrier
  rw [Complex.cos_eq]
  simp only [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero,
    neg_zero]
  rcases hs with rfl|rfl
  · rw [one_mul, one_mul, show k*(z.im-R) = -(k*(R-z.im)) by ring, sinh_neg]
    ring
  · simp only [neg_mul, one_mul, sub_neg_eq_add, add_comm z.im R]
    ring

def gain (D T : ℝ) := (1/D) * sinh (π/D) / sinh (π/D*(T+1))

theorem gain_pos {D T : ℝ} (hd : 0 < D) (ht : 0 ≤ T) : 0 < gain D T :=
  div_pos (mul_pos (by positivity) (sinh_pos_iff.mpr (by positivity)))
    (sinh_pos_iff.mpr (by positivity))

theorem rectangle {D T u B M : ℝ} {f : ℂ → ℂ} (hu : 0 < u) (hud : u ≤ D)
    (ht : 0 ≤ T) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (strip D))
    (hM : ∀ z ∈ strip D, ‖f z‖ ≤ M)
    (hsmall : ∀ x ∈ Icc (u/2) (u/2+D), ‖f x‖ ≤ M * exp (-B))
    {z : ℂ} (hx : z.re = u) (hy : |z.im| ≤ T) :
    ‖f z‖ ≤ M * exp (-(gain D T * u * B)) := by
  obtain ⟨s,hs,hsz⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*z.im = |z.im| := by
    rcases le_total 0 z.im with h|h
    · exact ⟨1,Or.inl rfl,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,Or.inr rfl,by simp [abs_of_nonpos h]⟩
  have hd := hu.trans_le hud
  let k := π/D
  let R := T+1
  let a := u/2
  let U := {w : ℂ | (a ≤ w.re ∧ w.re ≤ a+D) ∧ (0 ≤ s*w.im ∧ s*w.im ≤ R)}
  have hclosed : IsClosed U :=
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
        ((isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)).inter
          (isClosed_le (continuous_const.mul Complex.continuous_im) continuous_const))
  have hsU : U ⊆ strip D := by
    rintro w ⟨⟨h₁,h₂⟩,_⟩
    dsimp [a] at h₁ h₂
    exact ⟨by linarith,by linarith⟩
  have hbounded : Bornology.IsBounded U := by
    refine isBounded_iff_forall_norm_le.mpr ⟨a+D+R,?_⟩
    rintro w ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    refine (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add ?_ ?_)
    · rwa [abs_of_nonneg ((half_pos hu).le.trans h₁)]
    · rw [← one_mul |w.im|, show (1:ℝ) = |s| by rcases hs with rfl|rfl <;> simp,
        ← abs_mul,abs_of_nonneg h₃]
      exact h₄
  have hk : 0 < k := by unfold k; positivity
  have hr : 0 < R := by unfold R; positivity
  have hp := sinh_pos_iff.mpr (mul_pos hk hr)
  let c := B / sinh (k*R)
  have hc : 0 ≤ c := div_nonneg hb hp.le
  let g := fun w => f w * Complex.exp ((c:ℂ)*barrier k a R s w)
  have hg : DiffContOnCl ℂ g U := by
    apply DifferentiableOn.diffContOnCl
    rw [hclosed.closure_eq]
    apply (hf.mono hsU).mul
    unfold barrier
    fun_prop
  have gnorm (w : ℂ) : ‖g w‖ = ‖f w‖ * exp (c*(sin (k*(w.re-a))*sinh (k*(R-s*w.im)))) := by
    simp only [g,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,barrier_re hs]
  have edge (w : ℂ) (hw : w ∈ frontier U) : ‖g w‖ ≤ M := by
    have hw' : w ∈ U := hclosed.frontier_subset hw
    have ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hw'
    rw [gnorm]
    by_cases h : s*w.im = 0
    · have hi : w.im = 0 := (mul_eq_zero.mp h).resolve_left (by rcases hs with rfl|rfl <;> norm_num)
      have hsmall' := hsmall w.re ⟨h₁,h₂⟩
      rw [show (w.re:ℂ) = w by apply Complex.ext <;> simp [hi]] at hsmall'
      rw [h,sub_zero]
      refine (mul_le_mul_of_nonneg_right hsmall' (exp_pos _).le).trans ?_
      rw [mul_assoc,← exp_add]
      apply mul_le_of_le_one_right hm
      apply exp_le_one_iff.mpr
      have hle := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hp.le (sin_le_one (k*(w.re-a)))) hc
      rw [show c * sinh (k*R) = B from div_mul_cancel₀ B hp.ne'] at hle
      linarith only [hle]
    have zero : sin (k*(w.re-a))*sinh (k*(R-s*w.im)) = 0 := by
      rcases h₁.eq_or_lt with e|l
      · rw [← e,sub_self,mul_zero,sin_zero,zero_mul]
      rcases h₂.eq_or_lt with e|r
      · rw [e,add_sub_cancel_left,show k*D = π from div_mul_cancel₀ π hd.ne',sin_pi,zero_mul]
      rcases h₄.eq_or_lt with e|v
      · rw [e,sub_self,mul_zero,sinh_zero,mul_zero]
      have ho := (Ioo_mem_nhds l r)
      have hu' := Ioo_mem_nhds (lt_of_le_of_ne h₃ (Ne.symm h)) v
      apply (hw.2 _).elim
      apply mem_interior_iff_mem_nhds.mpr
      have hv : Continuous fun z : ℂ => s*z.im := continuous_const.mul Complex.continuous_im
      filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds ho,
        hv.continuousAt.preimage_mem_nhds hu'] with z hz hz'
      exact ⟨⟨hz.1.le,hz.2.le⟩,hz'.1.le,hz'.2.le⟩
    rw [zero,mul_zero,exp_zero,mul_one]
    exact hM w (hsU hw')
  have hz : z ∈ U := by
    change (a ≤ z.re ∧ z.re ≤ a+D) ∧ (0 ≤ s*z.im ∧ s*z.im ≤ R)
    rw [hx,hsz]
    dsimp [a,R]
    exact ⟨⟨by linarith,by linarith⟩,abs_nonneg _,by linarith⟩
  have H := Complex.norm_le_of_forall_mem_frontier_norm_le hbounded hg edge (subset_closure hz)
  rw [gnorm,hx,hsz] at H
  have hsin : u/D ≤ sin (k*(u-a)) := by
    rw [show k*(u-a) = π/2*(u/D) by unfold k a; ring]
    exact le_sin_mul (by positivity) ((div_le_one hd).mpr hud)
  have hsh : sinh k ≤ sinh (k*(R-|z.im|)) := sinh_le_sinh.mpr
    (le_mul_of_one_le_right hk.le (by dsimp [R]; linarith))
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_mul hsin hsh (sinh_pos_iff.mpr hk).le ((by positivity : 0 ≤ u/D).trans hsin)) hc
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)) H
  refine le_trans (le_of_eq ?_) hle
  unfold gain c k R
  ring

end KS.RealTime
