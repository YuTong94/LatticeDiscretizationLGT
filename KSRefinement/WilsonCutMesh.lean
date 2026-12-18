import KSRefinement.WilsonCutRegularity

/-!
# Mesh inequalities for the two phases of the comparison
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Real
variable {K t u τ A : ℝ} {f g : Data N} {a : Vertex N}
variable {Y : ℝ → Data N} {M m : ℕ} [NeZero M] {z : Data M} {Z : ℝ → Data M}
variable {δ E : ℝ}
variable {b : ℝ} {V : ℝ → Config N} {W : ℝ → Config M}

structure FineEnough (M : ℕ) (K : ℝ) : Prop where
  scale : Scale K
  bound : mesh M * K^12001 ≤ 1

namespace FineEnough
variable (h : FineEnough M K)
include h

theorem fits {n : ℕ} (p : Power K n A) (hn : n ≤ 12001) : mesh M * A ≤ 1 :=
  (mul_le_mul_of_nonneg_left (p.raise hn).le (mesh_pos M).le).trans h.bound

theorem chart {n : ℕ} (p : Power K n A) (hn : n+1 ≤ 12001) : mesh M * A ≤ K⁻¹ := by
  rw [← one_div,le_div_iff₀ h.scale.pos,mul_assoc]
  exact h.fits (p.mul h.scale.base) hn

theorem late_mesh : mesh M * (2*late K) ≤ (late K)⁻¹ := by
  have k := h.scale
  have hp := k.pos
  have aux (n : ℕ) (hn : n+n ≤ 12001) : mesh M * (2*K^n) ≤ (K^n)⁻¹ := by
    rw [← one_div,le_div_iff₀ (pow_pos hp n),mul_assoc]
    exact h.fits (((k.constant 2).mul (k.power n)).mul (k.power n)) (by omega)
  exact aux 6000 (by decide)

theorem curvature (hn : N = M*m) : bend K ≤ (N:ℝ)^2 := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ N)
  have k := h.scale
  have he : mesh N * K^140 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mesh_order hn) (k.power 140).nn).trans
      (h.fits (k.power 140) (by decide))
  rw [mesh,inv_mul_le_iff₀ (zero_lt_one.trans_le hN),mul_one] at he
  exact he.trans ((pow_one (N:ℝ)).symm.trans_le (pow_le_pow_right₀ hN (by decide)))

end FineEnough

theorem fine_enough (k : Scale K) (hm : mesh M^(1/10:ℝ) * K^12001 ≤ 1) :
    FineEnough M K ∧ mesh M^(1/10:ℝ) ≤ cutTime K := by
  have hp := k.pos
  have hh := mesh_pos M
  have he : mesh M ≤ mesh M^(1/10:ℝ) := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hh (mesh_le _) (by norm_num))
  refine ⟨⟨k,(mul_le_mul_of_nonneg_right he (by positivity)).trans hm⟩,?_⟩
  rw [cutTime,← one_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ k.one (by decide : 60 ≤ 12001))
    (by positivity)).trans hm

end KS.SpatialFlow.Local
