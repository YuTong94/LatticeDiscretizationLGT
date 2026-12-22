import KSRefinement.GaussianMoments

/-!
# Absolute moments in a bounded perturbation of the independent shell

A single scalar integral works for every dimension. Products may use
the same coordinate more than once.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Reconstruction Set Finset Real
open scoped NNReal

def constant (D : ℝ) (n : ℕ) : ℝ :=
  ∫ z, (|z|+D)^n ∂gaussianReal 0 1

theorem constant_nonneg {D : ℝ} (hd : 0 ≤ D) (n : ℕ) : 0 ≤ constant D n :=
  integral_nonneg fun _ => by positivity

variable {I J : Type} [Fintype J] {D u : ℝ} {t : ℝ≥0} {V : Row J → ℝ}

theorem normal_scalar (D : ℝ) (n : ℕ) (i : J) :
    Integrable (fun z : Row J => (|z i|+D)^n) (normals J) ∧
    (∫ z : Row J, (|z i|+D)^n ∂normals J) = constant D n := by
  refine ⟨((Moments.normal ⟨(measurable_pi_apply i).aemeasurable, coordinate_law i⟩).abs.add (Moments.const _)) n, ?_⟩
  unfold constant
  rw [← coordinate_law i, integral_map_of_stronglyMeasurable (measurable_pi_apply i) (by apply Measurable.stronglyMeasurable; fun_prop)]

theorem moment_integrable (hm : Bounded V) (u : ℝ) (n : ℕ) (i : J) :
    Integrable (fun x => |x i| ^ n) (tilt (law J t) V u) :=
  hm.integrable_tilt _ ((moments_coord t i).abs n)

variable [DecidableEq J]

theorem moment (hm : Bounded V) (hv : Differentiable ℝ V) (hs : Slope V D)
    (hd : 0 ≤ D) (ht : t ≠ 0) (ht' : (t:ℝ) ≤ 1) (hu : u ∈ Icc (0:ℝ) 1)
    (n : ℕ) (i : J) :
    (∫ x, |x i| ^ n ∂tilt (law J t) V u) ≤ √(t:ℝ) ^ n * constant D n := by
  obtain ⟨F,hf,hc⟩ := coupling hm hv hs hd ht hu
  have hi := (hf.integrable_comp ((moment_integrable (t := t) hm u n i).aestronglyMeasurable)).mpr
    (moment_integrable hm u n i)
  have h₀ := (normal_scalar D n i).1.const_mul (√(t:ℝ) ^ n)
  rw [← (normal_scalar D n i).2,← integral_const_mul,← hf.map_eq,
    integral_map_of_stronglyMeasurable hf.measurable (by apply Measurable.stronglyMeasurable; fun_prop)]
  apply integral_mono hi h₀
  intro z
  change |F z i| ^ n ≤ √(t:ℝ) ^ n * (|z i|+D)^n
  rw [← mul_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have he := (abs_sub_abs_le_abs_sub _ _).trans (hc z i)
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at he
  have ht₁ : (t:ℝ) ≤ √(t:ℝ) := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right (by positivity) ht')
  linarith [mul_le_mul_of_nonneg_left ht₁ hd]

omit [DecidableEq J] in
theorem abs_prod_bound (s : Finset I) (v : I → ℝ) (h : s.Nonempty) :
    |∏ i ∈ s, v i| ≤ ∑ i ∈ s, |v i| ^ s.card := by
  obtain ⟨i,hi,he⟩ := s.exists_max_image (fun j => |v j|) h
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _ ∈ s, |v i| := prod_le_prod₀ (fun _ _ => abs_nonneg _) he
    _ = |v i| ^ s.card := Finset.prod_const _
    _ ≤ _ := single_le_sum (f := fun j => |v j| ^ s.card) (fun j _ => pow_nonneg (abs_nonneg _) _) hi

theorem mixed_moment (hm : Bounded V) (hv : Differentiable ℝ V) (hs : Slope V D)
    (hd : 0 ≤ D) (ht : t ≠ 0) (ht' : (t:ℝ) ≤ 1) (hu : u ∈ Icc (0:ℝ) 1)
    (s : Finset I) (v : I → J) :
    (∫ x, |∏ i ∈ s, x (v i)| ∂tilt (law J t) V u) ≤
      √(t:ℝ) ^ s.card * (1 + s.card * constant D s.card) := by
  have := hm.prob (law J t) u
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  have h₀ := hm.integrable_tilt u (Moments.prod s (fun i => moments_coord t (v i))).integrable
  have h₁ (i : I) (_ : i ∈ s) := moment_integrable (t := t) hm u s.card (v i)
  refine (integral_mono h₀.abs (integrable_finsetSum _ h₁)
    (fun x => abs_prod_bound s (fun i => x (v i)) he)).trans ?_
  rw [integral_finsetSum _ h₁]
  refine (sum_le_sum fun i _ => moment hm hv hs hd ht ht' hu s.card (v i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith [pow_nonneg (Real.sqrt_nonneg (t:ℝ)) s.card]

end KS.Shell
