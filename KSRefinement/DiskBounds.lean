import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Uniform perturbation on complex balls

Apply Schwarz to a single complex line through the center. The auxiliary
size D can be a mesh-dependent norm of an input vector. It cancels from
the choice of radius.
-/

noncomputable section
namespace KS.Disk
open Set Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {x z : E} {f : E → F} {R A ε D : ℝ}

def shrink (R A ε : ℝ) := min R (ε*R/(3*A))

theorem positive (hR : 0 < R) (hA : 0 < A) (he : 0 < ε) : 0 < shrink R A ε := by
  unfold shrink
  positivity

omit [NormedSpace ℂ E] in
theorem enlarge (h : z ∈ ball x (shrink R A ε)) : z ∈ ball x R :=
  ball_subset_ball (min_le_left _ _) h

theorem difference (hR : 0 < R) (hA : 0 < A) (he : 0 < ε) (hD : 0 ≤ D)
    (hf : ∀ u ∈ ball x R, DifferentiableAt ℂ f u)
    (hb : ∀ u ∈ ball x R, ‖f u‖ ≤ A * D)
    (hz : z ∈ ball x (shrink R A ε)) : ‖f z - f x‖ ≤ ε * D := by
  by_cases hd : D = 0
  · rw [hd,mul_zero]
    refine (norm_sub_le _ _).trans ?_
    have h := add_le_add (hb z (enlarge hz)) (hb x (mem_ball_self hR))
    simpa only [hd,mul_zero,add_zero] using h
  by_cases h : z = x
  · simp [h,mul_nonneg he.le hD]
  have hd' : 0 < D := lt_of_le_of_ne hD (Ne.symm hd)
  let w := ((‖z-x‖:ℂ)⁻¹) • (z-x)
  let g (t : ℂ) := x + t • w
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) (sub_ne_zero.mpr h)
  have hg (t) (ht : t ∈ ball (0:ℂ) R) : g t ∈ ball x R := by
    simpa [g,dist_eq_norm,norm_smul,hw] using ht
  have hg₀ : g 0 = x := by simp [g]
  have hf' : DifferentiableOn ℂ (f ∘ g) (ball 0 R) := by
    intro t ht
    exact ((hf _ (hg t ht)).comp t (by unfold g; fun_prop)).differentiableWithinAt
  have hmap : MapsTo (f ∘ g) (ball 0 R) (ball ((f ∘ g) 0) (3*A*D)) := by
    intro t ht
    rw [mem_ball,dist_eq_norm,Function.comp_apply,Function.comp_apply,hg₀]
    exact (norm_sub_le _ _).trans_lt ((add_le_add (hb _ (hg t ht))
      (hb x (mem_ball_self hR))).trans_lt (by linarith only [mul_pos hA hd']))
  have hx : ‖z-x‖ < R := by simpa only [mem_ball,dist_eq_norm] using enlarge hz
  have hlt : ‖z-x‖ < ε*R/(3*A) := by
    rw [mem_ball,dist_eq_norm,shrink] at hz
    exact (lt_min_iff.mp hz).2
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf' (hmap.mono_right ball_subset_closedBall)
    (show (‖z-x‖:ℂ) ∈ ball 0 R by simpa using hx)
  have ht : g (‖z-x‖:ℂ) = z := by
    have hp : (‖z-x‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    unfold g w
    rw [smul_smul,mul_inv_cancel₀ hp,one_smul,add_sub_cancel]
  rw [Function.comp_apply,Function.comp_apply,ht,hg₀,dist_eq_norm,dist_zero_right,
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans_eq
    (by field_simp))

theorem away (hR : 0 < R) (hA : 0 < A) (he : 0 < ε)
    (hf : ∀ u ∈ ball x R, DifferentiableAt ℂ f u)
    (hb : ∀ u ∈ ball x R, ‖f u‖ ≤ A) (hx : ε ≤ ‖f x‖)
    (hz : z ∈ ball x (shrink R A (ε/2))) : ε/2 ≤ ‖f z‖ := by
  have hh := difference hR hA (half_pos he) zero_le_one hf (by simpa using hb) hz
  rw [mul_one] at hh
  linarith only [hh,hx,norm_sub_norm_le (f x) (f z),norm_sub_rev (f x) (f z)]

end KS.Disk
