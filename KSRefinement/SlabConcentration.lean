import KSRefinement.SlabCoordinates
import KSRefinement.YMStein
import KSRefinement.ShellCoupling

/-!
# Concentration of normal coordinates as the heat time tends to zero
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}


def variance (G s : ℝ) := (G*s).toNNReal

theorem variance_pos {s : ℝ} (hg : 0 < G) (hs : 0 < s) :
    0 < variance G s := Real.toNNReal_pos.mpr (mul_pos hg hs)

theorem variance_value {s : ℝ} (hg : 0 < G) (hs : 0 < s) :
    (variance G s : ℝ) = G*s := Real.coe_toNNReal _ (mul_pos hg hs).le

theorem concentrate {J : Type} [Fintype J] (hg : 0 < G) (hd : 0 < d)
    {f : ℝ → Shell.Row J → ℝ} {L : ℝ}
    (hm : ∀ᶠ s in 𝓝[>] 0, Measurable (f s))
    (hb : ∃ B, ∀ᶠ s in 𝓝[>] 0, ∀ x, ‖x‖ < d → |f s x| ≤ B)
    (hl : ∀ x : ℝ → Shell.Row J, Tendsto x (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun s => f s (x s)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun s => ∫ x in ball 0 d, Shell.density (variance G s) x * f s x)
      (𝓝[>] 0) (𝓝 L) := by
  let μ := Reconstruction.normals J
  let h (s : ℝ) := (ball (0 : Shell.Row J) d).indicator (f s)
  let Z (s : ℝ) (x : Shell.Row J) := fun i => √(variance G s : ℝ)*x i
  have hZ (s : ℝ) : MeasurePreserving (Z s) μ (Shell.law J (variance G s)) :=
    Shell.scale J (variance G s)
  have hs (x : Shell.Row J) : Tendsto (fun s => Z s x) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun s => √(variance G s : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun s => √(G*s)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul G).sqrt
      apply hc.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [variance_value hg hs]
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Pi.zero_apply,zero_mul] using hu.mul_const (x i)
  obtain ⟨B,hb⟩ := hb
  have hh : Tendsto (fun s => ∫ x, h s (Z s x) ∂μ) (𝓝[>] 0) (𝓝 (∫ _ : Shell.Row J, L ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => |B|) _ _ (integrable_const _)
    · exact ae_of_all _ fun x => (hl _ (hs x)).congr'
        (((hs x).eventually (ball_mem_nhds _ hd)).mono fun s hx =>
          (indicator_of_mem (show Z s x ∈ ball 0 d from hx) (f s)).symm)
    · exact hm.mono fun s hms => ((hms.indicator measurableSet_ball).comp
        (hZ s).measurable).aestronglyMeasurable
    filter_upwards [hb] with s hbs
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    unfold h
    by_cases he : Z s x ∈ ball 0 d
    · rw [indicator_of_mem he]
      exact (hbs _ (mem_ball_zero_iff.mp he)).trans (le_abs_self _)
    rw [indicator_of_not_mem he,abs_zero]
    exact abs_nonneg _
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
  apply hh.congr'
  filter_upwards [hm,self_mem_nhdsWithin] with s hs' hs''
  have h' : Measurable (h s) := hs'.indicator measurableSet_ball
  rw [← integral_map (μ := μ) (hZ s).measurable.aemeasurable
    (f := h s) h'.aestronglyMeasurable,(hZ s).map_eq,
    (Shell.density_transfer (variance_pos hg hs'').ne' _).2]
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold h
  by_cases he : x ∈ ball 0 d <;> simp [he]

end KS.Microscopic
