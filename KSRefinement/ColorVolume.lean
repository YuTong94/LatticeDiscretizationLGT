import KSRefinement.HaarLinkChart

/-!
# Lebesgue measure in scalar and link coordinates
-/
noncomputable section
namespace KS.Cube
open MeasureTheory Set Metric
open scoped ENNReal

variable {I : Type} [Fintype I]

def separate (I : Type) : (I → Color) ≃ᵐ (I × Fin 3 → ℝ) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  measurable_invFun := measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j)

theorem separate_preserves (I : Type) [Fintype I] : MeasurePreserving (separate I) := by
  refine ⟨(separate I).measurable,?_⟩
  rw [volume_pi (ι := I × Fin 3)]
  refine (Measure.pi_eq fun s hs => ?_).symm
  have he : separate I ⁻¹' univ.pi s =
      univ.pi (fun i : I => univ.pi (fun j => s (i,j))) := by
    ext x
    simp [Set.mem_pi,separate]
    rfl
  rw [Measure.map_apply (separate I).measurable (MeasurableSet.univ_pi hs),
    he,volume_pi,Measure.pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => by rw [volume_pi,Measure.pi_pi]

def colors (x : I × Fin 3 → ℝ) (i : I) : Color := fun j => x (i,j)

theorem colors_continuous (I : Type) : Continuous (colors (I := I)) :=
  continuous_pi fun i => continuous_pi fun j => continuous_apply (i,j)

theorem colors_smooth (n : ℕ) (i : I) : ContDiff ℝ n (fun x => colors x i) :=
  contDiff_pi.mpr fun j => contDiff_apply ℝ (fun _ => ℝ) (i,j)

theorem colors_norm_lt {x : I × Fin 3 → ℝ} {d : ℝ} (hd : 0 < d) :
    ‖x‖ < d ↔ ∀ i, ‖colors x i‖ < d := by
  simp only [pi_norm_lt_iff hd,Prod.forall,colors]

theorem colors_box {d : ℝ} (hd : 0 < d) :
    (colors (I := I)) ⁻¹' univ.pi (fun _ => ball 0 d) = ball 0 d := by
  ext x
  simp only [mem_preimage,mem_pi,mem_univ,forall_const,mem_ball_zero_iff,colors_norm_lt hd]

theorem colors_volume {d : ℝ} (hd : 0 < d) :
    MeasurePreserving (colors (I := I)) (volume.restrict (ball 0 d))
      (Measure.pi (fun _ => volume.restrict (ball 0 d))) := by
  have h := (MeasurePreserving.symm _ (separate_preserves I)).restrict_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_ball (x := (0:Color)) (ε := d))
  change MeasurePreserving (colors (I := I))
    (volume.restrict (colors ⁻¹' univ.pi (fun _ => ball 0 d)))
    (volume.restrict (univ.pi fun _ => ball 0 d)) at h
  rw [colors_box hd,volume_pi (ι := I),Measure.restrict_pi_pi] at h
  exact h

end KS.Cube
