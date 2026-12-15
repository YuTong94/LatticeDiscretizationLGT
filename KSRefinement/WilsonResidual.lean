import KSRefinement.WilsonStencil
import KSRefinement.TaylorFourth

/-!
# Cubic and fourth-order estimates in physical coordinates

A single compact neighborhood in the fixed patch space controls
every torus. The dimensionless residual costs three powers of the
mesh, exactly compensating the prefactor in physical time.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Smooth Finset
variable {p q : Patch} {f g : Data N} {C A B : ℝ} {o : Component}

def Tame (C : ℝ) : Prop := ∀ o : Component, ∀ p : Patch, ‖p‖ < 2 → AtBound 4 (law o) p C

theorem tame_exists : ∃ C : ℝ, 1 ≤ C ∧ Tame C := by
  choose R hR h using fun o => compact_bounds
    (isCompact_closedBall (0 : Patch) 2) (law_smooth 4 o)
  refine ⟨1 + ∑ o, R o,le_add_of_nonneg_right (sum_nonneg fun o _ => zero_le_one.trans (hR o)),?_⟩
  intro o p hp
  have hc : R o ≤ 1 + ∑ o, R o :=
    (single_le_sum (f := R) (fun i _ => zero_le_one.trans (hR i)) (mem_univ o)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact ⟨(zero_le_one.trans (hR o)).trans hc,(law_smooth 4 o).contDiffAt,fun j hj =>
    (h o j hj p (mem_closedBall_zero_iff.mpr hp.le)).trans hc⟩

theorem Tame.nn (h : Tame C) : 0 ≤ C := (h (0,0) 0 (by simp)).nonneg

def tail (N : ℕ) (o : Component) (p : Patch) :=
  (N:ℝ)^3 * residual (law o) (mesh N • p)

def remainder (f : Data N) : Data N := fun o x => tail N o (patch x f)

def nonlinear (f : Data N) : Data N := (stencil N).eval f + remainder f

theorem rate_split (f : Data N) : rate f = Δ N f + nonlinear f := by
  ext o x
  simp only [Pi.add_apply,nonlinear,remainder,tail,rate,← laplace_apply,← stencil_scaled,
    Smooth.residual,law_zero,map_smul,smul_eq_mul]
  ring

theorem scaled_patch (N : ℕ) (p : Patch) :
    ‖mesh N • p‖ = mesh N * ‖p‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold mesh; positivity)]

theorem physical_scale (N : ℕ) [NeZero N] : (N:ℝ)^3 * mesh N^3 = 1 := by
  rw [← mul_pow,mesh,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_pow]

theorem Tame.tail_bound (h : Tame C) (o : Component) (hp : mesh N * ‖p‖ ≤ 1) :
    ‖tail N o p‖ ≤ C * ‖p‖^3 := by
  have he := ball_cubic (fun z hz => (h o z hz).lower (show 3 ≤ 4 by decide))
    (show ‖mesh N • p‖ < 2 by rw [scaled_patch]; exact hp.trans_lt one_lt_two)
  rw [scaled_patch] at he
  rw [tail,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^3)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)^3)).trans_eq ?_
  rw [mul_pow]
  linear_combination C * ‖p‖^3 * (physical_scale N)

theorem Tame.tail_diff (h : Tame C) (o : Component)
    (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ A) (ha : mesh N * A ≤ 1) :
    ‖tail N o p - tail N o q‖ ≤ C * A^2 * ‖p-q‖ := by
  have hm := (mesh_pos N).le
  have he := residual_lipschitz (fun z hz => (h o z hz).lower (show 3 ≤ 4 by decide))
    (show ‖mesh N • q‖ ≤ mesh N * A by rw [scaled_patch]; gcongr)
    (show ‖mesh N • p‖ ≤ mesh N * A by rw [scaled_patch]; gcongr)
    (ha.trans_lt one_lt_two)
  rw [← smul_sub,scaled_patch] at he
  rw [tail,tail,← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^3)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)^3)).trans_eq ?_
  linear_combination C * A^2 * ‖p-q‖ * (physical_scale N)

theorem Tame.tail_third (h : Tame C) (o : Component) (hp : mesh N * ‖p‖ ≤ 1) :
    ‖tail N o p - thirdTerm (law o) p‖ ≤ mesh N * C * ‖p‖^4 := by
  have he := ball_fourth (h o)
    (show ‖mesh N • p‖ < 2 by rw [scaled_patch]; exact hp.trans_lt one_lt_two)
  rw [scaled_patch,thirdTerm_scale,smul_eq_mul] at he
  have he' := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)^3)
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ (N:ℝ)^3),← norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (N:ℝ)^3),mul_sub,← mul_assoc,physical_scale,one_mul]
    at he'
  refine he'.trans_eq ?_
  linear_combination mesh N * C * ‖p‖^4 * (physical_scale N)

end KS.SpatialFlow.Local
