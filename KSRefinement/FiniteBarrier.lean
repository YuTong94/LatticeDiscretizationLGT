import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# First crossing and differential inequalities for a finite maximum
-/
noncomputable section
namespace KS
open Set Filter Topology
open scoped Classical
variable {I : Type} [Finite I] {f : ℝ → I → ℝ} {a b s t B D : ℝ}

theorem first_crossing (hc : ∀ i, ContinuousOn (fun t => f t i) (Icc a b))
    (h₀ : ∀ i, f a i < B) {i : I} (ht : t ∈ Icc a b) (hi : B ≤ f t i) :
    ∃ u ∈ Ioc a b, (∀ v ∈ Icc a u, ∀ j, f v j ≤ B) ∧ ∃ j, f u j = B := by
  let S := ⋃ j, {u | u ∈ Icc a b ∧ B ≤ f u j}
  have hS : IsCompact S := by
    apply IsCompact.of_isClosed_subset isCompact_Icc
    · exact isClosed_iUnion_of_finite fun j =>
        isClosed_Icc.isClosed_le continuousOn_const (hc j)
    intro u hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    exact hj.1
  obtain ⟨u,hu,hm⟩ := hS.exists_isLeast ⟨t,mem_iUnion.mpr ⟨i,ht,hi⟩⟩
  obtain ⟨j,hj,h⟩ := mem_iUnion.mp hu
  have hau : a < u := hj.1.lt_of_ne (by rintro rfl; exact not_le.mpr (h₀ j) h)
  have he (v : ℝ) (hv : v ∈ Icc a u) (k : I) : f v k ≤ B := by
    apply le_of_not_gt
    intro hh
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hv.1
      ((hc k).mono (Icc_subset_Icc_right (hv.2.trans hj.2))) ⟨(h₀ k).le,hh.le⟩
    have hwu := hm (mem_iUnion.mpr ⟨k,⟨hw.1,hw.2.trans (hv.2.trans hj.2)⟩,hw'.ge⟩)
    have : w = v := hw.2.antisymm (hv.2.trans hwu)
    subst w
    exact hh.ne hw'.symm
  exact ⟨u,⟨hau,hj.2⟩,he,j,(he u (right_mem_Icc.mpr hau.le) j).antisymm h⟩

theorem finite_barrier (hc : ∀ i, ContinuousOn (fun t => f t i) (Icc a b))
    (h₀ : ∀ i, f a i < B)
    (h : ∀ u ∈ Ioc a b, (∀ v ∈ Icc a u, ∀ j, f v j ≤ B) → ∀ j, f u j < B) :
    ∀ t ∈ Icc a b, ∀ i, f t i < B := by
  intro t ht i
  apply lt_of_not_ge
  intro hi
  obtain ⟨u,hu,he,j,hj⟩ := first_crossing hc h₀ ht hi
  exact (h u hu he j).ne hj

theorem deriv_at_maximum {g : ℝ → ℝ} (h : a < t) (hd : HasDerivAt g D t)
    (hg : ∀ u ∈ Icc a t, g u ≤ g t) : 0 ≤ D := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [Ico_mem_nhdsLT (show a-t < 0 by linarith)] with y hy
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hy.2.le)
    (sub_nonpos.mpr (hg _ ⟨by linarith [hy.1],by linarith [hy.2]⟩))


/-- The derivative need only be bounded at active maxima. -/
theorem finite_maximum (hab : a ≤ b) (hc : ∀ i, ContinuousOn (fun t => f t i) (Icc a b))
    (h₀ : ∀ i, f a i ≤ B)
    (hd : ∀ t ∈ Ioc a b, ∀ i, (∀ j, f t j ≤ f t i) →
      ∃ v, HasDerivAt (fun t => f t i) v t ∧ v ≤ D) (i : I) :
    f b i ≤ B + D*(b-a) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let ρ := ε/(1+(b-a))
  have ht : 0 < 1+(b-a) := by linarith
  have hρ := div_pos hε ht
  have hv : ρ*(1+(b-a)) = ε := div_mul_cancel₀ _ ht.ne'
  let g := fun u j => f u j - (D+ρ)*(u-a)
  have hg (j : I) : ContinuousOn (fun u => g u j) (Icc a b) :=
    (hc j).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have he (j : I) : g a j < B+ρ := by
    simp only [g,sub_self,mul_zero,sub_zero]
    exact (h₀ j).trans_lt (lt_add_of_pos_right B hρ)
  have hf : g b i < B+ρ := by
    apply lt_of_not_ge
    intro h
    obtain ⟨u,hu,ha,j,hj⟩ := first_crossing hg he (right_mem_Icc.mpr hab) h
    have hu' := right_mem_Icc.mpr hu.1.le
    obtain ⟨v,hdv,hle⟩ := hd u hu j fun k =>
      (sub_le_sub_iff_right ((D+ρ)*(u-a))).mp ((ha u hu' k).trans_eq hj.symm)
    have hm := deriv_at_maximum hu.1
      (hdv.sub (((hasDerivAt_id' u).sub_const a).const_mul (D+ρ)))
      (fun w hw => (ha w hw j).trans_eq hj.symm)
    rw [mul_one] at hm
    exact not_le.mpr ((lt_add_of_pos_right D hρ).trans_le (sub_nonneg.mp hm)) hle
  unfold g at hf
  linarith only [hf,hv]

end KS
