import KSRefinement.TaylorBall
import KSRefinement.DensityJet

/-!
# Substituting a second-order expansion into a smooth finite map

A uniform perturbation is charged additively. In particular an
exponentially small error need not be divisible by the input size.
-/
noncomputable section
namespace KS.Smooth
open Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {C : ℝ}

theorem half_bilinear_sub (B : E →L[ℝ] E →L[ℝ] F) (p q : E) :
    ‖(2:ℝ)⁻¹ • B p p - (2:ℝ)⁻¹ • B q q‖ ≤ ‖B‖ * ‖p-q‖ * (‖p‖+‖q‖) := by
  have hb (x y : E) : ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
    ((B x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))
  have he : B p p - B q q = B (p-q) p + B q (p-q) := by
    rw [map_sub,map_sub,ContinuousLinearMap.sub_apply]
    abel
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (2:ℝ)⁻¹ ≤ 1)).trans
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by ring))

theorem substitute_cubic [FiniteDimensional ℝ E]
    (hf : ∀ x, ContDiffAt ℝ (3:ℕ) f x) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x y z : E) (u δ : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ δ → δ ≤ C →
      ‖y‖ ≤ C*u → ‖z‖ ≤ C*u^2 → ‖x-y-z‖ ≤ δ+C*u^3 →
      ‖f x - f 0 - fderiv ℝ f 0 y - (fderiv ℝ f 0 z + secondTerm f y)‖ ≤
        B * (δ + u^3) := by
  let R := 4*C+1
  obtain ⟨D,hd,hh⟩ := AtBound.of_compact (isCompact_closedBall (0:E) R) 3
    (fun x _ => hf x)
  have hh' (x : E) (hx : ‖x‖ < R) := hh x (mem_closedBall_zero_iff.mpr hx.le)
  let H := fderiv ℝ (fderiv ℝ f) 0
  let K := D*C + D*(2*C)^3 + ‖H‖*C*(3*C)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨D+K,by positivity,?_⟩
  intro x y z u δ hu hu' hδ hδ' hy hz he
  have hz' := hz.trans (mul_le_mul_of_nonneg_left (by nlinarith : u^2 ≤ u) hc)
  have ha : ‖y+z‖ ≤ 2*C*u := (norm_add_le ..).trans ((add_le_add hy hz').trans_eq (by ring))
  have ha' : ‖y+z‖ < R := by unfold R; nlinarith
  have hx : ‖x‖ < R := by
    have h₀ := mul_le_mul_of_nonneg_left (show u^3 ≤ 1 from pow_le_one₀ hu hu') hc
    rw [← sub_add_eq_sub_sub] at he
    have h₁ : ‖x‖ ≤ ‖x-(y+z)‖ + ‖y+z‖ := by
      simpa using norm_add_le (x-(y+z)) (y+z)
    unfold R
    nlinarith
  have h₁ := (ball_lipschitz (fun a h => (hh' a h).lower (by norm_num : 1 ≤ 3)) ha' hx).trans
    (mul_le_mul_of_nonneg_left (show ‖x-(y+z)‖ ≤ δ+C*u^3 by rwa [sub_add_eq_sub_sub]) hd)
  have h₂ := (ball_cubic hh' ha').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ha 3) hd)
  have h₃ := half_bilinear_sub H (y+z) y
  rw [add_sub_cancel_left] at h₃
  have h₄ := h₃.trans (mul_le_mul (mul_le_mul_of_nonneg_left hz (norm_nonneg H))
    (add_le_add ha hy) (by positivity) (by positivity))
  have h₅ : ‖secondTerm f (y+z) - secondTerm f y‖ ≤ ‖H‖ * (C*u^2) * (2*C*u+C*u) := h₄
  rw [show f x - f 0 - fderiv ℝ f 0 y - (fderiv ℝ f 0 z + secondTerm f y) =
    (f x - f (y+z) + (f (y+z) - f 0 - fderiv ℝ f 0 (y+z) - secondTerm f (y+z))) +
    (secondTerm f (y+z) - secondTerm f y) by rw [map_add]; abel]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂)) h₅).trans
  calc
    _ = D*δ + K*u^3 := by unfold K; ring
    _ ≤ (D+K) * (δ+u^3) := by
      nlinarith only [mul_nonneg hd (pow_nonneg hu 3),mul_nonneg hk hδ]

end KS.Smooth
