import KSRefinement.AdjustedControl

/-!
# Adjusted expansion with a Gaussian surrogate

The linear interpolation uses the actual parent input. Only the
fluctuation in its linear term is replaced. The quadratic part can
use a completely different joint input.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real Cover
variable {i : ℕ} {p q : ChartData N T k}
open Torus
variable {a : KernelCost} {s C R G μ : ℝ}

def adjustedQuadratic (m : ℕ) (p : ChartData N T k) :=
  (2:ℝ)⁻¹ • Q.adjustedSecond N T m p p

namespace AdjustedControl
variable {Q : ShellChart A k} (h : Q.AdjustedControl s C μ)
include h

theorem quadratic_error (m : ℕ) (p q : ChartData N T k) :
    ‖Q.adjustedQuadratic m p - Q.adjustedQuadratic m q‖ ≤
      C * ‖p-q‖ * (‖p‖+‖q‖) := by
  let B := Q.adjustedSecond N T m
  have he : B p p - B q q = B (p-q) p + B q (p-q) := by
    rw [map_sub,map_sub,ContinuousLinearMap.sub_apply]
    abel
  unfold adjustedQuadratic
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (2:ℝ)⁻¹ ≤ 1)).trans
  change ‖B p p - B q q‖ ≤ _
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add (h.second N T m _ _)
    (h.second N T m _ _)).trans_eq (by ring))

theorem perturbed (hA : A.Regular) (ha : Q.R.Adequate) (hp : ‖p‖ < s)
    (hR : 0 ≤ R) (hz : Box.Fits N T R) (m : ℕ) (y : Source N T k → ℝ)
    (q : ChartData N T k) :
    ‖Q.adjusted m p - (angularField (2^m) k S.c p.1 + Q.noiseFirst N T m y) -
      Q.adjustedQuadratic m q‖ ≤ C * (exp (-μ*R) + ‖p‖^3) + C * ‖p.2-y‖ +
        C * ‖p-q‖ * (‖p‖+‖q‖) := by
  let r : ChartData N T k := (p.1,y)
  let L := Q.adjustedFirst N T m
  let H := Q.adjustedQuadratic (N := N) (T := T) m
  have he : L r = angularField (2^m) k S.c p.1 + Q.noiseFirst N T m y :=
    Q.adjustedFirst_split hA ha m r
  have h₁ : ‖L p - L r‖ ≤ C * ‖p.2-y‖ := by
    have h₀ : ‖p-r‖ = ‖p.2-y‖ := by
      change ‖(p.1-p.1,p.2-y)‖ = _
      rw [sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    rw [← map_sub,← h₀]
    exact h.first _ _ m _
  rw [← he]
  change ‖Q.adjusted m p - L r - H q‖ ≤ _
  rw [show Q.adjusted m p - L r - H q = (Q.adjusted m p - L p - H p +
    (L p - L r)) + (H p - H q) by abel]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (h.cubic _ _ m p hp R hR hz) h₁)) (h.quadratic_error m p q))

theorem noise_le (hA : A.Regular) (ha : Q.R.Adequate) (m : ℕ)
    (y : Source N T k → ℝ) : ‖Q.noiseFirst N T m y‖ ≤ C * ‖y‖ := by
  have h₀ := Q.adjustedFirst_split hA ha m (0, (0:Source N T k → ℝ))
  change Q.adjustedFirst N T m 0 = angularField (2^m) k S.c (0:Target N T → ℝ) +
    Q.noiseFirst N T m 0 at h₀
  rw [map_zero,map_zero,add_zero] at h₀
  have hb := h.first N T m (0,y)
  rw [Q.adjustedFirst_split hA ha] at hb
  simpa only [← h₀,zero_add,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hb

end AdjustedControl
end KS.Tile.ShellChart
