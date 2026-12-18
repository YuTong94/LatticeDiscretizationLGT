import KSRefinement.ShellCoupling
import KSRefinement.HistoryTail

/-!
# Uniform cost of leaving the smaller product ball in Section 4

The variance t is explicit. At radius c t^(49/100) the exponent is
t^(-1/50), with a single factor of the coordinate count.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Reconstruction
open scoped NNReal

variable {J : Type} [Fintype J] [DecidableEq J] {D u R a c : ℝ} {t : ℝ≥0}
  {V : Row J → ℝ}

def outside (J : Type) (R : ℝ) := {x : Row J | ∃ i, R ≤ |x i|}

omit [DecidableEq J] in
theorem outside_measurable (J : Type) [Fintype J] (R : ℝ) : MeasurableSet (outside J R) := by
  rw [outside,Set.ofPred_exists]
  simp only [← Real.norm_eq_abs]
  exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (measurable_pi_apply (X := fun _ : J => ℝ) i).norm

theorem tilted_tail (hm : Bounded V) (hv : Differentiable ℝ V) (hs : Slope V D)
    (hd : 0 ≤ D) (ht : t ≠ 0) (hu : u ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hr : √(t:ℝ) * a + D*t ≤ R) :
    (tilt (law J t) V u).real (outside J R) ≤
      2 * Fintype.card J * exp (-(a^2)/2) := by
  obtain ⟨F,hf,hc⟩ := coupling hm hv hs hd ht hu
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (pos_of_ne_zero ht)
  have hi : F ⁻¹' outside J R ⊆ outside J a := by
    rintro z ⟨i,hi⟩
    refine ⟨i,le_of_not_gt fun hz => ?_⟩
    have he := (abs_sub_abs_le_abs_sub _ _).trans (hc z i)
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at he
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hz (Real.sqrt_pos.mpr ht'))) (by linarith)
  rw [← hf.map_eq,Measure.real_def,Measure.map_apply hf.measurable (outside_measurable J R)]
  refine (measureReal_mono (μ := normals J) hi).trans ?_
  rw [outside,Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _i : J, 2 * exp (-(a^2)/2) :=
      Finset.sum_le_sum fun i _ => gaussian_tail (coordinate_law i) ha
    _ = _ := by simp; ring

theorem clipping (hm : Bounded V) (hv : Differentiable ℝ V) (hs : Slope V D)
    (hd : 0 ≤ D) (ht : t ≠ 0) (ht' : (t:ℝ) ≤ 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hc : 0 < c) (hsmall : D * √(t:ℝ) ≤ c/2) :
    (tilt (law J t) V u).real (outside J (c * (t:ℝ) ^ (49/100:ℝ))) ≤
      2 * Fintype.card J * exp (-(c^2 / 8) * (t:ℝ) ^ (-1/50:ℝ)) := by
  have htp : 0 < (t:ℝ) := by exact_mod_cast (pos_of_ne_zero ht)
  let a := c/2 * (t:ℝ) ^ (-1/100:ℝ)
  have h₁ : √(t:ℝ) * a = (c/2) * (t:ℝ) ^ (49/100:ℝ) := by
    unfold a
    rw [Real.sqrt_eq_rpow,mul_left_comm,← Real.rpow_add htp]
    norm_num
  have h₂ : D * t ≤ (c/2) * (t:ℝ) ^ (49/100:ℝ) := by
    calc
      D * t = (D * √(t:ℝ)) * √(t:ℝ) := by rw [mul_assoc,Real.mul_self_sqrt htp.le]
      _ ≤ _ := mul_le_mul hsmall (by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge htp ht' (by norm_num)) (by positivity) (by positivity)
  have hr : √(t:ℝ) * a + D*t ≤ c * (t:ℝ) ^ (49/100:ℝ) := by linarith
  refine (tilted_tail hm hv hs hd ht hu (by unfold a; positivity) hr).trans_eq ?_
  have ha : -(a^2)/2 = -(c^2 / 8) * (t:ℝ) ^ (-1/50:ℝ) := by
    unfold a
    rw [mul_pow,
      ← Real.rpow_mul_natCast htp.le]
    norm_num
    ring
  rw [ha]

end KS.Shell
