import KSRefinement.WilsonRestartSmoothing

/-!
# The contribution of the data at the restart time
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
namespace Restart
variable (h : Restart f g Y Z m K τ δ)
include h

theorem heat_error (hb : step b) (ht : t ∈ Icc δ τ) {x : Data N}
    {p : ℝ} {n : ℕ} (hx : Slope x (K^n*δ^p)) (hp : -2 ≤ p) :
    weightedGap b δ t (commutator M m (t-δ) x) ≤
      25*K^(n+1)*δ^(17/100:ℝ) := by
  have hk := h.scale.pos
  have hd := h.pos
  have hm := mesh_pos M
  refine (heat_comm h.aligned hb hd.le ht h.unit hx).trans ?_
  have hc := h.heat_cost
  calc
    _ ≤ 25*K*(K^n*δ^p)*mesh M := by gcongr
    _ = 25*K^(n+1)*(mesh M*δ^p) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.absorb hp) (by positivity)

theorem sampled_correction (hb : step b) (ht : t ∈ Icc δ τ) :
    weightedGap b δ t (P M (t-δ) (sample M N m (Y δ - P N δ f))) ≤
      K^10*δ^(17/100:ℝ) + 25*K^5*δ^(17/100:ℝ) := by
  obtain ⟨a,ha,hs⟩ := para_sample h.aligned hb (sub_nonneg.mpr ht.1)
  have hh := h.fine.smooth_correction h.pos ht ha
  have he := (h.fine.boot δ (Ioc_subset_Icc_self h.start)).gradient h.pos
  let v := Y δ - P N δ f
  rw [show P M (t-δ) (sample M N m v) = sample M N m (P N (t-δ) v) -
    commutator M m (t-δ) v by rw [commutator,sub_sub_cancel]]
  refine (weightedGap_sub _ h.pos.le ht.1 _ _).trans (add_le_add ?_
    (h.heat_error hb ht he (by norm_num)))
  exact (mul_le_mul_of_nonneg_left (hs _) (Real.rpow_nonneg (h.pos.le.trans ht.1) _)).trans hh

theorem initial_gap (hb : step b) (ht : t ∈ Icc δ τ) :
    weightedGap b δ t (P M (t-δ) (distanceAt m Y Z δ)) ≤ K^11*δ^(17/100:ℝ) := by
  have hd := h.pos
  have hk := h.scale.pos
  have he : distanceAt m Y Z δ = (P M δ g - sample M N m (P N δ f)) +
      ((Z δ - P M δ g) - sample M N m (Y δ - P N δ f)) := by
    rw [distanceAt,map_sub]
    abel
  rw [he,map_add,map_sub (P M (t-δ)) (Z δ - P M δ g)]
  refine (weightedGap_add _ hd.le ht.1 _ _).trans ((add_le_add
    ((warm hb hd.le ht h.unit _).trans (mul_le_mul_of_nonneg_left h.linear (by norm_num)))
    ((weightedGap_sub _ hd.le ht.1 _ _).trans (add_le_add
      (h.coarse.smooth_correction hd ht hb) (h.sampled_correction hb ht)))).trans ?_)
  have hh : 4*K + K^10 + K^10 + 25*K^5 ≤ K^11 := by
    have h₁ : K ≤ K^10 := le_self_pow₀ h.scale.one (by decide)
    have h₂ : K^5 ≤ K^10 := pow_le_pow_right₀ h.scale.one (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_right
      (show 31 ≤ K by linarith only [h.scale.large]) (pow_nonneg hk.le 10)
    linarith only [h₁,h₂,h₃]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hd.le (17/100)))
  exact le_of_eq (by ring)

end Restart
end KS.SpatialFlow.Local
