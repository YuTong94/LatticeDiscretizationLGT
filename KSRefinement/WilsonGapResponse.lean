import KSRefinement.WilsonGapDefect

/-!
# Response of the Wilson nonlinearity to a controlled difference

All powers refer to absolute time except the cost of differentiating
the difference, which uses time elapsed since restart.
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
variable {L : ℝ}

def Controlled (Y : ℝ → Data N) (Z : ℝ → Data M) (m : ℕ) (δ t L : ℝ) : Prop :=
  ∀ u ∈ Icc δ t, ∀ b, step b → weightedGap b δ u (distanceAt m Y Z u) ≤ L

theorem Controlled.value (h : Controlled Y Z m δ t L) (hδ : 0 < δ) (hu : u ∈ Icc δ t) :
    ‖distanceAt m Y Z u‖ ≤ L*u^(-(1/5):ℝ) :=
  (para_value (axis 0) (sub_nonneg.mpr hu.1) _).trans
    (unweight (hδ.trans_le hu.1) (h u hu _ (step_axis 0)))

theorem Controlled.gradient (h : Controlled Y Z m δ t L) (hδ : 0 < δ)
    (hu : u ∈ Ioo 0 (t-δ)) :
    Slope (distanceAt m Y Z (u+δ)) (L*(u+δ)^(-(1/5):ℝ)*u^(-(1/2):ℝ)) := by
  intro b hb
  have he := unweight (add_pos hu.1 hδ) (h _ (restart_maps δ t (Ioo_subset_Icc_self hu)) b hb)
  rw [add_sub_cancel_right] at he
  exact unweight hu.1 ((para_grad b u _).trans he)

namespace Restart

private theorem combine (K L : ℝ) (hs : 0 < s) (u : ℝ) :
    K * (K^2*s^(-53/200:ℝ) * (L*s^(-(1/5):ℝ)*u^(-(1/2):ℝ)) +
      L*s^(-(1/5):ℝ) * (K^2*s^(-153/200:ℝ))) +
      K*(K^2*s^(-53/200:ℝ))^2*(L*s^(-(1/5):ℝ)) =
    K*L*(K^2*s^(-93/200:ℝ)*u^(-(1/2):ℝ) +
      K^2*s^(-193/200:ℝ) + (K^2)^2*s^(-73/100:ℝ)) := by
  rw [← mul_assoc (K^2*s^(-53/200:ℝ)),mul_mul_mul_comm (K^2),
    mul_mul_mul_comm L (s^(-(1/5):ℝ)),mul_pow (K^2),← mul_assoc K ((K^2)^2),
    mul_mul_mul_comm (K*((K^2)^2)),← Real.rpow_mul_natCast hs.le,
    ← Real.rpow_add hs,← Real.rpow_add hs,← Real.rpow_add hs]
  rw [show (-53/200:ℝ)+ -(1/5) = -93/200 by norm_num,
    show (-(1/5):ℝ)+ -153/200 = -193/200 by norm_num,
    show (-53/200:ℝ)*↑(2:ℕ)+ -(1/5) = -73/100 by norm_num]
  ring

variable (h : Restart f g Y Z m K τ δ)
include h

theorem response_bound (ht : t ∈ Icc δ τ) (hc : Controlled Y Z m δ t L)
    (hu : u ∈ Ioo 0 (t-δ)) :
    ‖response m Y Z δ u‖ ≤ K*L*(K^2*(u+δ)^(-93/200:ℝ)*u^(-(1/2):ℝ) +
      K^2*(u+δ)^(-193/200:ℝ) + (K^2)^2*(u+δ)^(-73/100:ℝ)) := by
  have hk := h.scale.pos
  have hx := h.later ht hu
  have hs := hx.1
  have hm := h.mesh_le_time.trans (le_add_of_nonneg_left hu.1.le)
  have he := (h.fine.gradient hx).sample_bound h.aligned
  have hv := (sample_bound M m (Y (u+δ))).trans (h.fine.value hx)
  have hd := hc.value h.pos (restart_maps δ t (Ioo_subset_Icc_self hu))
  have hg := hc.gradient h.pos hu
  have hw := h.scale.smooth.nonlinear_diff (h.coarse.value hx) hv (h.fine.coarse_chart hx hm) he hg
  refine hw.trans ?_
  rw [← combine K L hs u]
  change mass * (_ + ‖distanceAt m Y Z (u+δ)‖ * _) + _ * ‖distanceAt m Y Z (u+δ)‖ ≤ _
  have hm' := h.scale.stencil_mass
  have hl := hg.nonneg
  gcongr

end Restart
end KS.SpatialFlow.Local
