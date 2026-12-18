import KSRefinement.WilsonWindowIteration

/-!
# Stability up to the last observation time

The amplification depends only on the uniform regularity parameter
and elapsed time. In particular it is independent of the mesh.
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

def growth (K a b : ℝ) := Real.exp (8*((b-a)*K^12+1))

theorem growth_bound (k : Scale K) (hab : a ≤ b) :
    (8:ℝ)^⌈(b-a)*K^12⌉₊ ≤ growth K a b := by
  have hp := k.pos
  have ht := sub_nonneg.mpr hab
  have hh : 8 ≤ Real.exp 8 := by linarith only [Real.add_one_le_exp 8]
  refine (pow_le_pow_left₀ (by norm_num) hh _).trans ?_
  rw [← Real.exp_natCast_mul,growth,Real.exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le (by norm_num)

namespace Window
variable (h : Window V W K a b)
include h

theorem propagate (hi : ‖gapField H a‖ ≤ E) (hm : mesh N ≤ E) (ht : t ∈ Icc a b)
    (he : growth K a b * E ≤ 1) : Remains H t ∧ ‖gapField H t‖ ≤ growth K a b * E := by
  have hn := (mesh_pos _).le.trans hm
  have hp := h.scale.pos
  have hh := mul_le_mul_of_nonneg_right (growth_bound h.scale (ht.1.trans ht.2)) hn
  have hw := (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a)
    (show 0 ≤ K^12 by positivity)).trans (Nat.le_ceil _)
  obtain ⟨hs,hv⟩ := h.iterate hi hm _ ht hw (hh.trans he)
  exact ⟨hs,hv.trans hh⟩

theorem stability (hab : a < b) (hi : ‖coord (V a) - coord (W a)‖ ≤ E) (hm : mesh N ≤ E)
    (he : growth K a b * E ≤ 1) :
    ∃ g : ℝ → Wilson.Gauge N, ∀ t ∈ Icc a b, ∀ x i,
      ‖(Wilson.gauge (g t) (V t) x i : Quat) - W t x i‖ ≤
        mesh N * (K * (growth K a b * E)) := by
  obtain ⟨H⟩ := h.exists_frame hab
  refine ⟨H.g,fun t ht x i => ?_⟩
  have hi' : ‖gapField H a‖ ≤ E := by
    rwa [gapField,Pi.sub_apply,H.field_initial,reference]
  obtain ⟨hs,hv⟩ := h.propagate hi' hm ht he
  obtain ⟨hy,hw⟩ := h.charts ht hs
  have hb := h.geometry.links_diff hy hw x i
  have h₁ : links (H.field t) = H.U t := (h.inside ht hs).inverse
  have h₂ : links (reference W t) = W t := (h.valid t ht).inverse
  rw [h₁,h₂,mul_left_comm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv h.scale.pos.le) (mesh_pos N).le)

end Window
end KS.SpatialFlow.Local
