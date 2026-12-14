import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Assignment of the classical critical value, equation (14)

Use only comparisons on a common feasible set. Squeezing the difference
quotient of the minimum proves the envelope identity without taking
derivatives of individual minimizing configurations. The minimum is
required for the total energy only.
-/

noncomputable section
namespace KS.Envelope
open Set Filter Topology

variable {E : Type} {q δ : E → ℝ} {m : ℝ → E}

def value (q δ : E → ℝ) (m : ℝ → E) (u : ℝ) := q (m u) + u * δ (m u)

def Minimizes (q δ : E → ℝ) (m : ℝ → E) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, value q δ m u ≤ q (m v) + u * δ (m v)

theorem Minimizes.slope_bounds (h : Minimizes q δ m) {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (he : v ≠ u) :
    slope (value q δ m) u v ∈ Icc (min (δ (m u)) (δ (m v))) (max (δ (m u)) (δ (m v))) := by
  have h₁ := h v hv u hu
  have h₂ := h u hu v hv
  rw [slope_def_field]
  unfold value at *
  rcases lt_or_gt_of_ne he with lt|lt
  · have hh := sub_neg.mpr lt
    exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg hh).mpr (by linarith)),
      ((div_le_iff_of_neg hh).mpr (by linarith)).trans (le_max_right _ _)⟩
  have hh := sub_pos.mpr lt
  exact ⟨(min_le_right _ _).trans ((le_div_iff₀ hh).mpr (by linarith)),
    ((div_le_iff₀ hh).mpr (by linarith)).trans (le_max_left _ _)⟩

theorem Minimizes.derivative (h : Minimizes q δ m)
    (hc : ContinuousOn (δ ∘ m) (Icc 0 1)) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (value q δ m) (δ (m u)) (Icc 0 1) u := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hh := (hc u hu).tendsto.mono_left
    (nhdsWithin_mono u (Set.diff_subset (s := Icc (0:ℝ) 1) (t := {u})))
  have h₁ := (tendsto_const_nhds (x := δ (m u))).min hh
  have h₂ := (tendsto_const_nhds (x := δ (m u))).max hh
  simp only [Function.comp_apply,min_self,max_self] at h₁ h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact (h.slope_bounds hu hv.1 hv.2).1
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (h.slope_bounds hu hv.1 hv.2).2

theorem Minimizes.integral (h : Minimizes q δ m) (hc : ContinuousOn (δ ∘ m) (Icc 0 1)) :
    q (m 1) + δ (m 1) = q (m 0) + ∫ u in (0:ℝ)..1, δ (m u) := by
  have hv : ContinuousOn (value q δ m) (Icc 0 1) :=
    fun _ hu => (h.derivative hc hu).continuousWithinAt
  have hi : ContinuousOn (δ ∘ m) (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hv
    (fun u hu => (h.derivative hc (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)) hi.intervalIntegrable
  simp only [value,Function.comp_def,one_mul,zero_mul,add_zero] at he
  rw [he]
  ring

variable {I : Type} [Fintype I] (Q D : I → E → ℝ)

def total (F : I → E → ℝ) (y : E) := ∑ i, F i y

def assigned (m : ℝ → E) (i : I) := Q i (m 0) + ∫ u in (0:ℝ)..1, D i (m u)

/-- The sum over roots agrees with the minimum before Taylor truncation. -/
theorem assignment (s : ℝ) (h : Minimizes (total Q) (total D) m)
    (hc : ∀ i, ContinuousOn (D i ∘ m) (Icc 0 1)) :
    s * (total Q (m 1) + total D (m 1)) = s * ∑ i, assigned Q D m i := by
  have hd : ContinuousOn (total D ∘ m) (Icc 0 1) :=
    continuousOn_finset_sum _ (fun i _ => hc i)
  rw [h.integral hd]
  unfold total assigned
  rw [Finset.sum_add_distrib,intervalIntegral.integral_finset_sum (fun i _ => ?_)]
  have hh : ContinuousOn (D i ∘ m) (uIcc 0 1) := by rw [uIcc_of_le zero_le_one]; exact hc i
  exact hh.intervalIntegrable

end KS.Envelope
