import KSRefinement.WilsonGapResponse

/-!
# Absorbing the nonlinear response on the first interval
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

theorem Short.stability (ht : Short K t) (k : Scale K) :
    ((1 + 8 * 3) * K / (7 / 200)) *
      (2 * K^2 * t^(47/200:ℝ) + (K^2)^2 * t^(47/100:ℝ)) ≤ 1/4 := by
  have h₁ := ht.small k (n := 4) (by norm_num) (p := 47/200) (by norm_num)
  have h₂ := ht.small k (n := 6) (by norm_num) (p := 47/100) (by norm_num)
  apply le_of_mul_le_mul_left _ k.pos
  linarith only [h₁,h₂,k.large]

namespace Restart

variable (h : Restart f g Y Z m K τ δ)
include h

theorem response_integral (hb : step b) (ht : t ∈ Ioc δ τ)
    (hl : 0 ≤ L) (hc : Controlled Y Z m δ t L) :
    weightedGap b δ t (Flow.picard (P M) (response m Y Z δ) (t-δ)) ≤ (1/4)*L := by
  have hs := Ioc_subset_Icc_self ht
  exact (Flow.stability_bound (P_contraction M) (heatDerivative hb) (by norm_num)
    h.scale.pos.le hl (sq_nonneg K) h.pos.le ht.1 (ht.2.trans h.unit)
    (conv_measurable (h.response_cont hs)) (fun _ => h.response_bound hs hc)).trans
      (mul_le_mul_of_nonneg_right
        ((h.fine.time.mono (h.pos.le.trans ht.1.le) ht.2).stability h.scale) hl)

theorem improve_gap (hb : step b) (ht : t ∈ Ioc δ τ)
    (hc : Controlled Y Z m δ t (K^13*δ^(17/100:ℝ))) :
    weightedGap b δ t (distanceAt m Y Z t) < K^13*δ^(17/100:ℝ) := by
  have hk := h.scale.pos
  have hd := h.pos
  rw [h.identity (Ioc_subset_Icc_self ht)]
  refine (weightedGap_sub b hd.le ht.1.le _ _).trans_lt ((add_le_add
    ((weightedGap_add b hd.le ht.1.le _ _).trans (add_le_add
      (h.initial_gap hb (Ioc_subset_Icc_self ht))
      ((weightedGap_add b hd.le ht.1.le _ _).trans (add_le_add
        (h.response_integral hb ht (by positivity) hc) (h.defect_integral hb ht)))))
    (h.linear_estimate hb ht)).trans_lt ?_)
  have hh : K^11 + (1/4)*K^13 + 7*K^10 + 74*K^10 < K^13 := by
    have h₁ : K^10 ≤ K^11 := pow_le_pow_right₀ h.scale.one (by norm_num)
    have h₂ : K^12 ≤ K^13 := pow_le_pow_right₀ h.scale.one (by norm_num)
    have h₃ := mul_lt_mul_of_pos_right
      (show 200 < K by linarith only [h.scale.large]) (pow_pos hk 11)
    rw [← pow_succ',show (11:ℕ)+1 = 12 from rfl] at h₃
    linarith only [h₁,h₂,h₃,pow_pos hk 11]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hd (17/100)))
  ring

theorem control : Controlled Y Z m δ τ (K^13*δ^(17/100:ℝ)) := by
  let F := fun t (b : Directions M) => weightedGap b.1 δ t (distanceAt m Y Z t)
  have hc (b : Directions M) : ContinuousOn (fun t => F t b) (Icc δ τ) :=
    weightedGap_cont b.1 δ (h.continuous.mono (Icc_subset_Icc_left h.pos.le))
  have hi (b : Directions M) : F δ b < K^13*δ^(17/100:ℝ) := by
    have hh := h.initial_gap b.2 (left_mem_Icc.mpr h.time)
    rw [sub_self,P_zero] at hh
    exact hh.trans_lt (mul_lt_mul_of_pos_right (pow_lt_pow_right₀
      (by linarith only [h.scale.large] : 1 < K) (by norm_num : 11 < 13))
        (Real.rpow_pos_of_pos h.pos _))
  have hm (t : ℝ) (ht : t ∈ Ioc δ τ)
      (hc : ∀ u ∈ Icc δ t, ∀ b, F u b ≤ K^13*δ^(17/100:ℝ)) (b : Directions M) :
      F t b < K^13*δ^(17/100:ℝ) :=
    h.improve_gap b.2 ht (fun u hu a ha => hc u hu ⟨a,ha⟩)
  exact fun t ht b hb => (finite_barrier hc hi hm t ht ⟨b,hb⟩).le

theorem H10 (ht : t ∈ Icc δ τ) :
    ‖Z t - sample M N m (Y t)‖ ≤ K^13*δ^(17/100:ℝ)*t^(-(1/5):ℝ) :=
  h.control.value h.pos ht

end Restart
end KS.SpatialFlow.Local
