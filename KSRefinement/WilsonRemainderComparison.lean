import KSRefinement.WilsonStencilComparison

/-!
# Comparing the cubic terms and the full nonlinearity

Only one mesh factor is lost from fourth order. The same cubic
polynomial on a fixed patch is used at both lattice spacings.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Finset Smooth Set
variable {M m : ℕ} [NeZero M] {f : Data N} {a : Vertex N} {b : Vertex M} {A B E K t τ : ℝ}

theorem Tame.tail_change (h : Tame K) (hn : N = M*m) (o : Component)
    {p : Patch} (hp : mesh M * ‖p‖ ≤ 1) :
    ‖tail M o p - tail N o p‖ ≤ 2 * mesh M * K * ‖p‖^4 := by
  have hm := mesh_order hn
  have he := h.tail_third o ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans hp)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (thirdTerm (law o) p) _).trans ?_
  rw [norm_sub_rev (thirdTerm _ _)]
  exact (add_le_add (h.tail_third o hp) (he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm h.nn) (by positivity)))).trans_eq (by ring)

theorem Tame.remainder_compare (h : Tame K) (hn : N = M*m) (hg : Slope f B)
    (hs : mesh M * ‖f‖ ≤ 1) :
    ‖remainder (sample M N m f) - sample M N m (remainder f)‖ ≤
      K * ‖f‖^2 * (4 * mesh M * B) + 2 * mesh M * K * ‖f‖^4 := by
  have hk := h.nn
  have hm := mesh_pos M
  have hb := hg.nonneg
  refine data_le (by positivity) fun o x => ?_
  have hp := patch_le (aligned N m x) f
  have he := h.tail_diff o ((patch_le x _).trans (sample_bound M m f)) hp hs
  have hc := h.tail_change hn o ((mul_le_mul_of_nonneg_left hp hm.le).trans hs)
  rw [Pi.sub_apply,Pi.sub_apply,sample_apply_raw]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tail M o (patch (aligned N m x) f)) _).trans ?_
  exact add_le_add (he.trans (mul_le_mul_of_nonneg_left (patch_sample hn hg x) (by positivity)))
    (hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp _) (by positivity)))

theorem Tame.nonlinear_compare (h : Tame K) (hn : N = M*m) (hg : Slope f B)
    (he : Second f E) (hs : mesh M * ‖f‖ ≤ 1) :
    ‖nonlinear (sample M N m f) - sample M N m (nonlinear f)‖ ≤
      mass * (5 * mesh M * (‖f‖ * E + B^2)) +
        (K * ‖f‖^2 * (4 * mesh M * B) + 2 * mesh M * K * ‖f‖^4) := by
  rw [nonlinear,nonlinear,map_add,add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add (stencil_compare hn hg he) (h.remainder_compare hn hg hs))

end KS.SpatialFlow.Local
