import KSRefinement.ShellDecoding
import KSRefinement.ShellRestriction

/-!
# Exact regular shell draws on a joint parameter space

An independent fallback sample corrects the law on the excluded set.
For every input in the smaller normal box, no fallback is used. This
pointwise statement is simultaneous in the background field.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Reconstruction
open scoped NNReal Classical

variable {X A J K : Type} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype J] [DecidableEq J] [Fintype K] {t : ℝ≥0} {c D : ℝ}
    {V : A → Row J → ℝ} {M : A → Measure X} {g : A → Row J → X}
    {s : A → Set (Row J)} {b : A → Set (Row K)}

theorem regular_draw (hm : Bounded (Function.uncurry V))
    (hv : ∀ y, Differentiable ℝ (V y)) (hs : ∀ y, Slope (V y) D)
    (ho : ∀ y, Overlap (M y) t (V y) (s y) (b y) (g y))
    (hg : Measurable (Function.uncurry g))
    (he : MeasurableSet {p : A × Row J | p.2 ∈ s p.1})
    (hi : ∀ y, box J (radius c t) ⊆ s y) (hj : ∀ y, box K c ⊆ b y)
    (ht : t ≠ 0) (ht' : (t:ℝ) ≤ 1) (hc : 0 < c) (hd : 0 ≤ D)
    (hx : exit (cutoff c t) ≤ 1/2) (hsmall : D * √(t:ℝ) ≤ c/2) :
    ∃ (F : A → Row J → Row J) (Y : A → Row J × X → X),
      Measurable (Function.uncurry F) ∧ Measurable (Function.uncurry Y) ∧
      (∀ y, MeasurePreserving (F y) (normals J) (tilt (law J t) (V y) 1)) ∧
      (∀ y, 0 < (M y).real univ ∧ MeasurePreserving (Y y)
        ((normals J).prod (cond (M y) univ)) (cond (M y) univ)) ∧
      (∀ y z i, |F y z i - √(t:ℝ) * z i| ≤ D*t) ∧
      ∀ y z, z ∈ box J (cutoff c t) → F y z ∈ s y ∧
        ∀ x, Y y (z,x) = g y (F y z) := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast (pos_of_ne_zero ht)
  have hz : 0 ≤ cutoff c t := by unfold cutoff; positivity
  obtain ⟨hr,hq⟩ := radius_bound hp ht' hc hsmall
  obtain ⟨F,hF,hF',hw⟩ := coupled_family hm hv hs hd ht (right_mem_Icc.mpr zero_le_one)
  let Y := fun y => corrected (F y ⁻¹' s y) (g y ∘ F y)
  refine ⟨F,Y,hF,?_,hF',?_,hw,?_⟩
  · have hp' : Measurable fun p : A × Row J × X => (p.1,F p.1 p.2.1) :=
      measurable_fst.prodMk (hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    exact Measurable.ite (hp' he) (hg.comp hp') (measurable_snd.comp measurable_snd)
  · intro y
    have hb : Bounded (V y) := hm.comp (measurable_const.prodMk measurable_id)
    have hp' := ((ho y).masses hb (hv y) (hs y) hd ht hz hx hr hq (hi y) (hj y)).2.2
    exact ⟨hp',(ho y).sample hb hp' (hF' y)⟩
  · intro y z h
    have hy := hi y (image_box (hw y) ht hr h)
    exact ⟨hy,fun x => ite_eq_left (show (z,x).1 ∈ F y ⁻¹' s y from hy)⟩

theorem history_inside {G r : ℝ} (hG : 0 < G) (hr : 0 < r)
    (hs : r^(1/200:ℝ) ≤ c/2 * G^(-1/100:ℝ)) :
    r^(-1/200:ℝ) ≤ cutoff c (G*r) := by
  rw [cutoff,mul_rpow hG.le hr.le,← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs (rpow_nonneg hr.le _))
  rw [← rpow_add hr]
  norm_num

end KS.Shell
