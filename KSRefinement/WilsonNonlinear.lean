import KSRefinement.WilsonResidual
import KSRefinement.StencilDifference

/-!
# Uniform nonlinear bounds for the Wilson log equation

The first-difference loss occurs only in the explicit quadratic
stencil. The remaining local term is cubic and loses no derivatives.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Smooth Finset
variable {p q : Patch} {f g : Data N} {C A B : ℝ} {o : Component}
variable {E : ℝ} {a : Vertex N}

theorem rate_continuous (N : ℕ) [NeZero N] : Continuous (rate (N := N)) :=
  continuous_pi fun o => continuous_pi fun x =>
    continuous_const.fun_mul ((law_smooth 1 o).continuous.comp
      (continuous_const.fun_smul (patch x).continuous))

theorem nonlinear_continuous (N : ℕ) [NeZero N] : Continuous (nonlinear (N := N)) := by
  have he : nonlinear (N := N) = fun f => rate f - Δ N f := by
    funext f
    rw [rate_split,add_sub_cancel_left]
  rw [he]
  exact (rate_continuous _).sub (Δ N).continuous

theorem patch_shift (x a : Vertex N) (f : Data N) :
    patch x (shift a f) = patch (x+a) f := by
  funext s
  rw [patch_apply,patch_apply,shift_apply,add_right_comm]

theorem rate_shift (a : Vertex N) (f : Data N) : rate (shift a f) = shift a (rate f) := by
  ext o x
  rw [shift_apply,rate,rate,patch_shift]

set_option maxRecDepth 4096 in
theorem nonlinear_shift (a : Vertex N) (f : Data N) :
    nonlinear (shift a f) = shift a (nonlinear f) := by
  ext o x
  simp only [nonlinear,Pi.add_apply,stencil_eval,remainder,patch_shift,shift_apply]

theorem Tame.remainder_bound (h : Tame C) (hf : mesh N * ‖f‖ ≤ 1) :
    ‖remainder f‖ ≤ C * ‖f‖^3 := by
  have := h.nn
  refine data_le (by positivity) fun i x => ?_
  exact (h.tail_bound i ((mul_le_mul_of_nonneg_left (patch_le x f) (mesh_pos N).le).trans hf)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (patch_le x f) _) h.nn)

theorem Tame.remainder_diff (h : Tame C)
    (hf : ‖f‖ ≤ A) (hg : ‖g‖ ≤ A) (ha : mesh N * A ≤ 1) :
    ‖remainder f - remainder g‖ ≤ C * A^2 * ‖f-g‖ := by
  have := h.nn
  refine data_le (by positivity) fun i x => ?_
  have he := h.tail_diff i ((patch_le x f).trans hf) ((patch_le x g).trans hg) ha
  rw [← map_sub] at he
  exact he.trans (mul_le_mul_of_nonneg_left (patch_le _ _) (by positivity))

theorem Tame.quadratic_compare (h : Tame C) (hf : mesh N * ‖f‖ ≤ 1)
    (hg : Slope g B) (hd : Slope (f-g) E) :
    ‖nonlinear f - (stencil N).eval g‖ ≤
      mass * (‖f‖ * E + ‖f-g‖ * B) + C * ‖f‖^3 := by
  rw [nonlinear,add_sub_right_comm]
  exact (norm_add_le ..).trans (add_le_add
    (Stencil.difference (stencil_bounded N) hg hd) (h.remainder_bound hf))

theorem Tame.nonlinear_bound (h : Tame C) (hf : mesh N * ‖f‖ ≤ 1) (hb : Slope f B) :
    ‖nonlinear f‖ ≤ mass * (‖f‖ * B) + C * ‖f‖^3 :=
  (norm_add_le ..).trans
    (add_le_add (Stencil.quadratic (stencil_bounded N) hb) (h.remainder_bound hf))

theorem Tame.nonlinear_diff (h : Tame C)
    (hf : ‖f‖ ≤ A) (hg : ‖g‖ ≤ A) (ha : mesh N * A ≤ 1) (hb : Slope g B) (hd : Slope (f-g) E) :
    ‖nonlinear f - nonlinear g‖ ≤
      mass * (A * E + ‖f-g‖ * B) + C * A^2 * ‖f-g‖ := by
  rw [nonlinear,nonlinear,add_sub_add_comm]
  refine (norm_add_le ..).trans (add_le_add ?_ (h.remainder_diff hf hg ha))
  exact (Stencil.difference (stencil_bounded N) hb hd).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hf hd.nonneg) le_rfl)
      mass_nonneg)

theorem Tame.nonlinear_gradient (h : Tame C) (hf : mesh N * ‖f‖ ≤ 1)
    (hb : Slope f B) (he : ∀ a, step a → Slope (D a f) E) :
    Slope (nonlinear f) (mass * (‖f‖ * E + B^2) + C * ‖f‖^2 * B) := by
  intro a ha
  have hm := mesh_pos N
  have hs : Slope (shift a f - f) (mesh N * E) := by
    intro b h₁
    rw [D_difference,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left (he _ ha _ h₁) hm.le
  have hu := h.nonlinear_diff (shift_norm a f) le_rfl hf hb hs
  rw [nonlinear_shift,D_difference,norm_smul,Real.norm_eq_abs,abs_of_pos hm] at hu
  apply le_of_mul_le_mul_left _ hm
  refine hu.trans ?_
  have := mass_nonneg
  have := h.nn
  have := hb.nonneg
  have hd := hb.shift_sub ha
  calc
    _ ≤ mass * (‖f‖ * (mesh N * E) + mesh N * B * B) + C * ‖f‖^2 * (mesh N * B) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd hb.nonneg))
          mass_nonneg)
        (mul_le_mul_of_nonneg_left hd (mul_nonneg h.nn (sq_nonneg _)))
    _ = _ := by ring

end KS.SpatialFlow.Local
