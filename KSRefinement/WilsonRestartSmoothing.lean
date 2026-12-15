import KSRefinement.WilsonRestart

/-!
# Later smoothing of the correction present at restart

The second Picard term can be large in the supremum norm at the
restart time. Its smoothed value only needs the one-grid tests.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Finset Smooth Set
variable {M m : ℕ} [NeZero M] {f : Data N} {a : Vertex N} {b : Vertex M} {A B E K t τ : ℝ}
open Real
variable {Y : ℝ → Data N} {δ u : ℝ}
variable {Z : ℝ → Data M} {g : Data M} {s : ℝ}
variable {v : Data M}

theorem para_zero (b : Vertex M) (v : Data M) : para b 0 v = ‖v‖ := by
  simp [para,Flow.parabolicNorm,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)]

theorem warm (hb : step b) (hδ : 0 ≤ δ) (ht : t ∈ Icc δ τ) (ht' : τ ≤ 1) (v : Data M) :
    weightedGap b δ t (P M (t-δ) v) ≤ 4*‖v‖ := by
  refine (weightedGap_le b ht ht' hδ _).trans ?_
  rcases ht.1.eq_or_lt with hh | hh
  · rw [hh,sub_self,P_zero,para_zero]
    linarith only [norm_nonneg v]
  exact para_heat (sub_pos.mpr hh) ((sub_le_self _ hδ).trans (ht.2.trans ht')) hb v

theorem heat_comm (hn : N = M*m) (hb : step b) (hδ : 0 ≤ δ) (ht : t ∈ Icc δ τ)
    (ht' : τ ≤ 1) (hf : Slope f A) :
    weightedGap b δ t (commutator M m (t-δ) f) ≤ 25 * comparisonCost * A * mesh M := by
  refine (weightedGap_le b ht ht' hδ _).trans ?_
  rcases ht.1.eq_or_lt with hh | hh
  · rw [hh,sub_self,commutator,P_zero,P_zero,sub_self,para_zero,norm_zero]
    have := comparisonCost_pos
    have := mesh_pos M
    have := hf.nonneg
    positivity
  exact hf.commutator_para hn hb (sub_pos.mpr hh) ((sub_le_self _ hδ).trans (ht.2.trans ht'))

theorem para_mono (b : Vertex M) (v : Data M) (hs : 0 ≤ s) (hst : s ≤ t) :
    para b s v ≤ para b t v :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs hst (by norm_num))
    (norm_nonneg _))

theorem Early.smooth_picard (h : Early f K τ Y) (hδ : 0 < δ)
    (ht : t ∈ Icc δ τ) (ha : step a) :
    weightedGap a δ t (P N (t-δ) (secondFlow (stencil N) f δ)) ≤
      750*K^2*δ^(17/100:ℝ) := by
  have ht' := ht.2.trans h.time.unit
  have hh := h.data.prepared.second_later ha hδ (sub_nonneg.mpr ht.1)
    (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hh
  exact (mul_le_mul_of_nonneg_left (para_mono _ _ (sub_nonneg.mpr ht.1)
    (sub_le_self _ hδ.le)) (Real.rpow_nonneg (hδ.le.trans ht.1) _)).trans hh

theorem Early.smooth_correction (h : Early f K τ Y) (hδ : 0 < δ)
    (ht : t ∈ Icc δ τ) (ha : step a) :
    weightedGap a δ t (P N (t-δ) (Y δ - P N δ f)) ≤ K^10*δ^(17/100:ℝ) := by
  have hd : δ ∈ Ioc 0 τ := ⟨hδ,ht.1.trans ht.2⟩
  have he := (para_value a hδ.le _).trans (h.remainder_estimate hd ha)
  have hk := h.scale.pos
  have hr := he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hδ (hd.2.trans h.time.unit)
      (by norm_num : (17/100:ℝ) ≤ 41/200)) (by positivity))
  rw [h.decompose (Ioc_subset_Icc_self hd),add_sub_cancel_left,map_add]
  refine (weightedGap_add _ hδ.le ht.1 _ _).trans ((add_le_add
    (h.smooth_picard hδ ht ha) ((warm ha hδ.le ht h.time.unit _).trans
      (mul_le_mul_of_nonneg_left hr (by norm_num)))).trans ?_)
  have hh : 750*K^2 + 4*K^9 ≤ K^10 := by
    have h₁ : K^2 ≤ K^9 := pow_le_pow_right₀ h.scale.one (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right
      (show 754 ≤ K by linarith only [h.scale.large]) (pow_nonneg hk.le 9)
    linarith only [h₁,h₂]
  rw [← mul_assoc (4:ℝ),← add_mul]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

end KS.SpatialFlow.Local
