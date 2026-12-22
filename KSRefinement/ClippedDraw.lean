import KSRefinement.ClippedQuantile

/-!
# A sharp quantile draw with an explicit total variation loss

Only the local slope enters the pointwise displacement. The global
slope is used to control the exceptional mass for both measures.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Reconstruction
open scoped NNReal Classical
variable {X A J K : Type} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype J] [DecidableEq J] [Fintype K] {t : ℝ≥0} {c D d r R ε L H : ℝ}
    {V W : Row J → ℝ} {M : Measure X} {g : Row J → X}
    {s : Set (Row J)} {b : Set (Row K)}

def clipFee (J : Type) [Fintype J] (c t : ℝ) :=
  2*exit (cutoff c t)*Fintype.card J

theorem clipFee_eq (J : Type) [Fintype J] (c : ℝ) {t : ℝ} (ht : 0 < t) :
    clipFee J c t = 4*Fintype.card J*exp (-(c^2/8) * t^(-1/50:ℝ)) := by
  rw [clipFee,exit_cutoff ht,neg_mul]
  ring

theorem Overlap.clipped_draw (h : Overlap M t V s b g)
    (hm : Bounded V) (hv : Differentiable ℝ V) (hs : Slope V D)
    (hi : box J (radius c t) ⊆ s) (hj : box K c ⊆ b)
    (ht : t ≠ 0) (ht' : (t:ℝ) ≤ 1) (hc : 0 < c) (hd : 0 ≤ D)
    (hx : exit (cutoff c t) ≤ 1/2) (hsmall : D * √(t:ℝ) ≤ c/2)
    (hl : LocalSlope V (radius c t) L) (hL : 0 ≤ L) :
    0 < M.real univ ∧ ∃ F : Row J → Row J, Measurable F ∧
      Comparison.tv (cond M univ) ((normals J).map (g ∘ F)) ≤ clipFee J c t ∧
      (∀ z i, |F z i - √(t:ℝ) * z i| ≤ L*t) ∧
      ∀ z ∈ box J (cutoff c t), F z ∈ box J (radius c t) ∧ F z ∈ s := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast (pos_of_ne_zero ht)
  have hz : 0 ≤ cutoff c t := by unfold cutoff; positivity
  have ha : 0 ≤ radius c t := by unfold radius; positivity
  obtain ⟨hr,hq⟩ := radius_bound hp ht' hc hsmall
  obtain ⟨_,_,hM⟩ := h.masses hm hv hs hd ht hz hx hr hq hi hj
  have hh : LocalSlope V (radius c t) (min D L) := fun x h' i => le_min (hs x i) (hl x h' i)
  obtain ⟨F,hF,hf⟩ := clipped_coupling hm hv hh (le_min hd hL) ha ht
  have hf' (z i) : |F z i - √(t:ℝ)*z i| ≤ D*t :=
    (hf z i).trans (mul_le_mul_of_nonneg_right (min_le_left ..) t.val_nonneg)
  refine ⟨hM,F,hF.measurable,?_,fun z i =>
    (hf z i).trans (mul_le_mul_of_nonneg_right (min_le_right ..) t.val_nonneg),fun z h' => ?_⟩
  · rw [← Measure.map_map h.read hF.measurable,hF.map_eq]
    have hb : 1 - clipFee J c t ≤ exp (-(2 * exit (cutoff c t) * Fintype.card J)) := by
      rw [clipFee,sub_eq_neg_add]
      exact add_one_le_exp _
    exact h.clip_tv hM hm (bounded_clamp hm _) (box_measurable _ _) hi (clamp_box V)
      (hb.trans (tilted_box hm hv hs hd (right_mem_Icc.mpr zero_le_one) hz hx ht hr))
      (hb.trans (box_mass hF hf' hz hx ht hr))
  have h₂ : F z ∈ box J (radius c t) := image_box hf' ht hr h'
  exact ⟨h₂,hi h₂⟩

theorem Overlap.shrinking_draw (h : Overlap M t V s b g)
    (hm : Bounded V) (hv : Differentiable ℝ V) (hs : Slope V D)
    (hi : box J (radius c t) ⊆ s) (hj : box K c ⊆ b)
    (ht : t ≠ 0) (ht' : (t:ℝ) ≤ 1) (hc : 0 < c) (hd : 0 ≤ D)
    (hx : exit (cutoff c t) ≤ 1/2) (hsmall : D * √(t:ℝ) ≤ c/2)
    (hl : ∀ w, ‖w‖ ≤ radius c t → ∀ i,
      |fderiv ℝ V w (Pi.single i 1)| ≤ H * (d+‖w‖)) (hH : 0 ≤ H) (hd' : 0 ≤ d) :
    0 < M.real univ ∧ ∃ F : Row J → Row J, Measurable F ∧
      Comparison.tv (cond M univ) ((normals J).map (g ∘ F)) ≤ clipFee J c t ∧
      (∀ z, ‖F z - √(t:ℝ) • z‖ ≤ H * (d + radius c t) * t) ∧
      ∀ z ∈ box J (cutoff c t), F z ∈ box J (radius c t) ∧ F z ∈ s := by
  have ha : 0 ≤ radius c t := by unfold radius; positivity
  have hu : LocalSlope V (radius c t) (H * (d + radius c t)) :=
    fun x hw i => (hl x hw i).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hH)
  obtain ⟨hM,F,hF,hc',hf,hh⟩ := h.clipped_draw hm hv hs hi hj ht ht' hc hd hx hsmall hu
    (by positivity)
  exact ⟨hM,F,hF,hc',fun z => (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    (fun i => hf z i),hh⟩

end KS.Shell
