import KSRefinement.SignalGauge
import KSRefinement.GaussianCoefficient

/-!
# The positive local assignment and its infinite coefficient matrix

The full double series is absolutely convergent. Its diagonal
evaluation is exactly a sum of squares of time-dependent responses.
-/

noncomputable section
namespace KS.SlabTime
open Real Finset
open Cover (Edge Field Tempered)
open Fiber (Alias Dir)

variable {N : ℕ} {c : ℝ} {A : Field}

theorem root_abs (hc : Short c) (hN : 0 < N) (ha : Tempered A)
    (u : Alias N) (i : Dir) :
    Summable (fun b => ‖A b • channel N c b (site 0 u) i‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
    ((ha.summable (exponent_pos hc.1)).mul_left (curveCost c))
  refine (norm_smul (A b) (channel N c b (site 0 u) i)).le.trans ?_
  rw [Real.norm_eq_abs,Cover.damped,mul_left_comm (curveCost c)]
  exact mul_le_mul_of_nonneg_left (channel_root hc hN _ _ _) (abs_nonneg _)

theorem curve_pair (a b : ℝ) (f g : Curve) :
    mean ((a • f) * (b • g)) = mean (f*g) * (a*b) := by
  change pairing (a • f) (b • g) = pairing f g * _
  rw [pairing_smul,pairing_comm,pairing_smul,pairing_comm]
  ring

private theorem square_series {R : Type} [NormedRing R] [CompleteSpace R]
    {f : Edge → R} {S : R} (h : HasSum f S) (hs : Summable (fun b => ‖f b‖)) :
    HasSum (fun b : Edge × Edge => f b.1 * f b.2) (S * S) :=
  h.mul h (summable_mul_of_summable_norm hs hs)

theorem quadratic_sum {f : Edge → Curve} {S : Curve}
    (h : HasSum (fun b => A b • f b) S) (hs : Summable (fun b => ‖A b • f b‖)) :
    HasSum (fun b : Edge × Edge => mean (f b.1 * f b.2) * (A b.1 * A b.2))
      (kinetic S) := by
  let L := (ContinuousMap.evalCLM ℝ (1:Time)).comp J
  have hp := square_series (f := fun b => A b • f b) h hs
  change HasSum _ (L (S*S))
  refine (hp.map L L.continuous).congr_fun (fun b => ?_)
  exact (curve_pair (A b.1) (A b.2) (f b.1) (f b.2)).symm

theorem kinetic_sum (hc : Short c) (hN : 0 < N) (ha : Tempered A)
    (u : Alias N) (i : Dir) :
    HasSum (fun b : Edge × Edge => mean (channel N c b.1 (site 0 u) i *
      channel N c b.2 (site 0 u) i) * (A b.1 * A b.2))
        (kinetic (signal N c A (site 0 u) i)) := by
  have h := root_sum hc hN ha u i
  have hs := root_abs hc hN ha u i
  exact quadratic_sum (f := fun b => channel N c b (site 0 u) i) h hs

theorem power_sum (hc : Short c) (hN : 0 < N) (ha : Tempered A) (u : Alias N) :
    HasSum (fun b : Edge × Edge => density N c (site 0 u) b.1 b.2 * (A b.1 * A b.2))
      (power c (signal N c A (site 0 u))) := by
  have h := hasSum_sum (s := univ) fun i _ => (kinetic_sum hc hN ha u i).mul_left (factor c i)
  refine h.congr_fun fun b => ?_
  simp only [density,sum_mul,mul_assoc]

theorem assigned_sum (hc : Short c) (hN : 0 < N) (ha : Tempered A) :
    HasSum (fun b : Edge × Edge => rooted N c 0 b.1 b.2 * (A b.1 * A b.2))
      (assigned N c 0 A) := by
  have h := (hasSum_sum (s := univ) (fun u _ => power_sum hc hN ha u)).div_const ((N:ℝ)^3)
  refine h.congr_fun fun b => ?_
  simp only [rooted,cube,div_mul_eq_mul_div,sum_mul]

end KS.SlabTime
