import KSRefinement.WilsonBootstrap

/-!
# Rough initial data for the physical Wilson flow

The field used below is chosen on the entire first interval by
a vertex gauge. It represents the actual links at every time.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Real
variable {K t u τ A : ℝ} {f g : Data N} {a : Vertex N}
variable {Y : ℝ → Data N}
open MeasureTheory
variable {V : ℝ → Config N}

structure Early (f : Data N) (K τ : ℝ) (Y : ℝ → Data N) : Prop where
  data : Initial f K
  time : Short K τ
  start : Y 0 = f
  boot : Bootstrap f Y K τ
  equation : Forced Y (fun u => nonlinear (Y u)) (Icc 0 τ)

theorem Initial.evolve (h : Initial f K) (ht : Short K τ) (hp : 0 < τ)
    (hv : Evolves V ((N:ℝ)^2) 0) (hi : V 0 = links f) :
    ∃ H : Framed V 0 0 τ, Early f K τ H.field ∧
      ∀ u ∈ Icc 0 τ, links (H.field u) = Wilson.gauge (H.g u) (V u) := by
  obtain ⟨H⟩ := framed_exists hv continuousOn_const hp
  have hb := h.bootstrap ht H hv hi
  refine ⟨H,⟨h,ht,h.field_zero H hi,hb,h.forced ht H hv hi le_rfl hb⟩,fun u hu => ?_⟩
  have h₀ : Inside (V 0) := by
    rw [hi]
    exact h.scale.chart.inside (h.mesh_small.start h.scale h.prepared)
  exact (H.inside hv h.scale.chart h₀ hu (fun _ hw =>
    h.chart ht hb (Icc_subset_Icc_right hu.2 hw))).inverse

namespace Early

theorem scale (h : Early f K τ Y) : Scale K := h.data.scale

theorem restrict (h : Early f K τ Y) (ht : t ∈ Icc 0 τ) : Early f K t Y :=
  ⟨h.data,h.time.mono ht.1 ht.2,h.start,
    fun u hu => h.boot u (Icc_subset_Icc_right ht.2 hu),
    h.equation.mono (Icc_subset_Icc_right ht.2)⟩

theorem continuous (h : Early f K τ Y) : ContinuousOn Y (Icc 0 τ) := h.equation.continuous

theorem value (h : Early f K τ Y) (ht : t ∈ Ioc 0 τ) :
    ‖Y t‖ ≤ K^2*t^(-53/200:ℝ) := h.data.value h.time h.boot ht

theorem gradient (h : Early f K τ Y) (ht : t ∈ Ioc 0 τ) :
    Slope (Y t) (K^2*t^(-153/200:ℝ)) := h.data.gradient h.time h.boot ht

theorem chart (h : Early f K τ Y) (ht : t ∈ Icc 0 τ) :
    mesh N * ‖Y t‖ ≤ K⁻¹ := h.data.chart h.time h.boot ht

theorem decompose (h : Early f K τ Y) (ht : t ∈ Icc 0 τ) :
    Y t = P N t f + (secondFlow (stencil N) f t + error f Y t) :=
  sub_eq_iff_eq_add'.mp (picard_split (h.restrict ht).equation ht.1 h.start)

theorem remainder_estimate (h : Early f K τ Y) (ht : t ∈ Ioc 0 τ) (ha : step a) :
    para a t (error f Y t) ≤ K^9 * t^(41/200:ℝ) := by
  have he := h.restrict (Ioc_subset_Icc_self ht)
  exact he.data.H6 he.time he.boot he.continuous ht.1 ha

end Early
end KS.SpatialFlow.Local
