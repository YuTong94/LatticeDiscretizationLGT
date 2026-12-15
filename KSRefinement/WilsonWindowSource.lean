import KSRefinement.WilsonWindow

/-!
# Scale of the relative forcing on one short interval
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

namespace Window

private theorem coefficients (k : Scale K) :
    4*K^2 + 28*K^3 ≤ K^5 := by
  have h₂ : K^2 ≤ K^3 := pow_le_pow_right₀ k.one (by norm_num)
  have h₄ : K^4 ≤ K^5 := pow_le_pow_right₀ k.one (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (show 32 ≤ K by linarith only [k.large])
    (pow_nonneg k.pos.le 3)
  linarith only [h₂,h₄,hh]

omit [NeZero N] in
private theorem combine (k : Scale K) (hy : 0 ≤ A) (ha : A ≤ L) (hm : mesh N ≤ L)
    (hr : 0 < r) (hr' : r ≤ 1) :
    mass * (2*K * (L*r^(-(1/2):ℝ)) + A*K) + K*(2*K)^2*A + 24*K^2*K*A + K*mesh N*K ≤
      K^5*L*r^(-(1/2):ℝ) := by
  have hp := k.pos
  have hl := hy.trans ha
  let z := L*r^(-(1/2):ℝ)
  have hz : L ≤ z := le_mul_of_one_le_right hl
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr' (by norm_num))
  have he := ha.trans hz
  have hh := hm.trans hz
  have hw := k.stencil_mass
  have hn := hl.trans hz
  have h₁ : mass * (2*K*z + A*K) ≤ K*(2*K*z + z*K) := by gcongr
  have h₂ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K*(2*K)^2)
  have h₃ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 24*K^2*K)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hp.le) hp.le
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans ?_
  rw [mul_assoc (K^5)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coefficients k) hn)
  exact le_of_eq (by ring)

variable (h : Window V W K a b)
include h

theorem source (hd : a ≤ d) (ht : t ≤ b) (hw : t-d ≤ 1) (hs : Remains H d)
    (hl : L ≤ 1) (hm : mesh N ≤ L) (hc : OnSlab H d t L) (hu : u ∈ Ioo d t) :
    ∃ q, HasDerivWithinAt (gapField H) (Δ N (gapField H u) + q) (Icc d t) u ∧
      ‖q‖ ≤ K^5*L*(u-d)^(-(1/2):ℝ) := by
  have hr := (hs.extend hc hl).before hu.2.le
  have he := hc.value (Ioo_subset_Icc_self hu)
  have hi : u ∈ Icc a b := ⟨hd.trans hu.1.le,hu.2.le.trans ht⟩
  obtain ⟨e,hq,hb⟩ := H.gap_deriv h.geometry h.physical hi (h.close _ hi) (h.valid _ hi)
    h.scale.pos.le (h.inside hi hr)
  refine ⟨_,hq.mono (Icc_subset_Icc hd ht),?_⟩
  have hx : ‖reference W u‖ ≤ 2*K := (h.size _ hi).trans (by linarith only [h.scale.pos])
  have hv := h.geometry.relative_bound h.scale (h.field_size hi (he.trans hl)) hx
    (h.mesh_small.trans h.scale.chart.unit) (h.slope _ hi) (hc.slope (Ioo_subset_Ioc_self hu))
  exact (norm_add_le ..).trans ((add_le_add hv hb).trans (combine h.scale (norm_nonneg _) he hm
    (sub_pos.mpr hu.1) ((sub_le_sub_right hu.2.le d).trans hw)))

end Window
end KS.SpatialFlow.Local
