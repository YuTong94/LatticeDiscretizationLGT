import KSRefinement.WilsonReference
import KSRefinement.SpatialDuhamelWindow

/-!
# Stability data for a physical path and a blocked reference

One large parameter controls the reference, the chart and the
nonlinear estimates. The moving gauge persists as long as the
difference has size at most one in physical units.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Smooth Finset
variable {J K A B C E : ℝ} {f g X : Data N} {U : Config N}
  {x : Vertex N} {i : Fin 2} {a b t : ℝ} {s : Set ℝ}
variable {V W : ℝ → Config N} {R : ℝ → Data N}
variable {H : Framed V (reference W) a b} {L d u r : ℝ} {v : Vertex N}

structure Window (V W : ℝ → Config N) (K a b : ℝ) : Prop where
  scale : Scale K
  geometry : Geometry K
  mesh_small : mesh N * (2*K) ≤ K⁻¹
  initial : Inside (V a)
  physical : Evolves V ((N:ℝ)^2) a
  close : ∀ t ∈ Icc a b, CloseMotion W K (Icc a b) t
  valid : ∀ t ∈ Icc a b, Inside (W t)
  size : ∀ t ∈ Icc a b, ‖reference W t‖ ≤ K
  slope : ∀ t ∈ Icc a b, Slope (reference W t) K

def gapField (H : Framed V (reference W) a b) := H.field - reference W

def Remains (H : Framed V (reference W) a b) (t : ℝ) :=
  ∀ u ∈ Icc a t, ‖gapField H u‖ ≤ 1

def OnSlab (H : Framed V (reference W) a b) (d t L : ℝ) :=
  ∀ u ∈ Icc d t, ∀ v, step v → para v (u-d) (gapField H u) ≤ L

theorem OnSlab.value (h : OnSlab H d t L) (hu : u ∈ Icc d t) : ‖gapField H u‖ ≤ L :=
  (para_value _ (sub_nonneg.mpr hu.1) _).trans (h _ hu _ (step_axis 0))

theorem OnSlab.slope (h : OnSlab H d t L) (hu : u ∈ Ioc d t) :
    Slope (gapField H u) (L*(u-d)^(-(1/2):ℝ)) :=
  fun v hv => unweight (sub_pos.mpr hu.1)
    ((para_grad v (u-d) _).trans (h _ (Ioc_subset_Icc_self hu) _ hv))

theorem Remains.extend (h : Remains H d) (hs : OnSlab H d t L) (hl : L ≤ 1) :
    Remains H t := by
  intro u hu
  rcases le_total u d with he | he
  · exact h u ⟨hu.1,he⟩
  exact (hs.value ⟨he,hu.2⟩).trans hl

theorem Remains.before (h : Remains H t) (hu : u ≤ t) : Remains H u :=
  fun _ hv => h _ (Icc_subset_Icc_right hu hv)

namespace Window
variable (h : Window V W K a b)
include h

theorem exists_frame (hab : a < b) : Nonempty (Framed V (reference W) a b) :=
  framed_exists h.physical (reference_continuous h.close) hab

theorem continuous (H : Framed V (reference W) a b) : ContinuousOn (gapField H) (Icc a b) :=
  (H.continuous h.physical).sub (reference_continuous h.close)

theorem field_size (ht : t ∈ Icc a b) (he : ‖gapField H t‖ ≤ 1) :
    ‖H.field t‖ ≤ 2*K := by
  refine (split_norm _ (reference W t)).trans ((add_le_add he (h.size _ ht)).trans ?_)
  linarith only [h.scale.one]

theorem inside (ht : t ∈ Icc a b) (hs : Remains H t) : Inside (H.U t) := by
  apply H.inside h.physical h.scale.chart h.initial ht
  intro u hu
  exact (mul_le_mul_of_nonneg_left (h.field_size (Icc_subset_Icc_right ht.2 hu) (hs _ hu))
    (mesh_pos N).le).trans h.mesh_small

theorem charts (ht : t ∈ Icc a b) (hs : Remains H t) :
    mesh N * ‖H.field t‖ ≤ 1 ∧ mesh N * ‖reference W t‖ ≤ 1 := by
  have hh := h.mesh_small.trans h.scale.chart.unit
  exact ⟨(mul_le_mul_of_nonneg_left
    (h.field_size ht (hs _ (right_mem_Icc.mpr ht.1))) (mesh_pos N).le).trans hh,
    (mul_le_mul_of_nonneg_left ((h.size _ ht).trans (by linarith only [h.scale.pos]))
      (mesh_pos N).le).trans hh⟩

end Window
end KS.SpatialFlow.Local
