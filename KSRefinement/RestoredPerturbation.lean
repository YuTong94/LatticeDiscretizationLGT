import KSRefinement.RestoredInverse

/-!
# Separating the sampled displacement and the Gaussian inputs

The linear and quadratic terms may be evaluated at different
surrogates. The first error includes the quantile displacement.
The second can remove the non-Gaussian part of the background.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real
open Cover
variable {i : ℕ} {p q : ChartData N T k}

namespace TaylorControl
variable {Q : ShellChart A k} {s C R : ℝ} {a : KernelCost}
  (ht : Q.TaylorControl s C a)
include ht

theorem linear_error (m i : ℕ) (p q : ChartData N T k) :
    ‖Q.linearAngle m i p - Q.linearAngle m i q‖ ≤ C * ‖p-q‖ := by
  unfold linearAngle
  rw [← map_sub]
  exact ((Q.firstAngle N T m i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (ht.jets N T m i).1 (norm_nonneg _))

theorem quadratic_error (m i : ℕ) (p q : ChartData N T k) :
    ‖Q.quadraticAngle m i p - Q.quadraticAngle m i q‖ ≤
      C * ‖p-q‖ * (‖p‖+‖q‖) := by
  let D := Q.secondAngle N T m i
  have hb (x y : ChartData N T k) : ‖D x y‖ ≤ C * ‖x‖ * ‖y‖ :=
    ((D x).le_opNorm y).trans (mul_le_mul_of_nonneg_right ((D.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (ht.jets N T m i).2 (norm_nonneg _))) (norm_nonneg _))
  have he : D p p - D q q = D (p-q) p + D q (p-q) := by
    rw [map_sub,map_sub,ContinuousLinearMap.sub_apply]
    abel
  unfold quadraticAngle
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (2:ℝ)⁻¹ ≤ 1)).trans
  change ‖D p p - D q q‖ ≤ _
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by ring))

theorem perturbed (hu : ∀ e, gap (lift U e) < Chart.width/4)
    (hp : ‖(coarseAngles N T (lift U),x)‖ < s) (hr : 0 ≤ R)
    (hz : Box.Fits N T R) (hy : Box.Fits (i+1) (i+1) R)
    (m : ℕ) (y : Source N T k → ℝ) (q : ChartData N T k) :
    let B := coarseAngles N T (lift U)
    let p := (B,x)
    ‖coarseAngles (N*2^k) (T*2^k) (lift (Q.restoration m U x)) -
      fullAngles N T k (Q.linearAngle m i (B,y)) - fullAngles N T k (Q.quadraticAngle m i q)‖ ≤
      a.size * exp (-a.rate*R) + C * ‖p‖^3 + C * ‖x-y‖ +
        C * ‖p-q‖ * (‖p‖+‖q‖) := by
  intro B p
  let F := fullAngles N T k
  let Z := coarseAngles (N*2^k) (T*2^k) (lift (Q.restoration m U x))
  let L := Q.linearAngle (N := N) (T := T) m i
  let H := Q.quadraticAngle (N := N) (T := T) m i
  have h₀ := ht.restored hu hp hr hz hy m
  have h₁ := (fullAngles_bound _).trans (ht.linear_error m i p (B,y))
  have h₂ := (fullAngles_bound _).trans (ht.quadratic_error m i p q)
  have he : ‖p - (B,y)‖ = ‖x-y‖ := by
    change ‖(B-B,x-y)‖ = _
    rw [sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  rw [map_sub,he] at h₁
  rw [map_sub] at h₂
  change ‖Z - F (L (B,y)) - F (H q)‖ ≤ _
  rw [show Z - F (L (B,y)) - F (H q) =
    (Z - F (L p) - F (H p) + (F (L p) - F (L (B,y)))) + (F (H p) - F (H q)) by abel]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h₀ h₁)) h₂)

end TaylorControl
end KS.Tile.ShellChart
