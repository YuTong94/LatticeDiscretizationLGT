import KSRefinement.AdjustedJets

/-!
# Cancellation of the gauge gradient and bounds on the linear triple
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

def noiseFirst (N T m : ℕ) [NeZero N] [NeZero T] :
    (Source N T k → ℝ) →L[ℝ] (Output N T k → ℝ) :=
  (Q.fullFirst N T m).comp (ContinuousLinearMap.inr ℝ _ _)

theorem adjustedFirst_eq (m : ℕ) (p : ChartData N T k) :
    Q.adjustedFirst N T m p = Q.fullFirst N T m p -
      angleGradient _ _ (linearGauge (2^m) k S.c p.1) := by
  funext e
  rw [Q.adjustedFirst_apply,adjust_first,Q.firstTriple_apply,edgeTriple]
  simp only [Pi.sub_apply,Pi.add_apply,angleGradient]
  change _ + Q.fullFirst N T m p e - _ = _
  ring

theorem adjustedFirst_split (hA : A.Regular) (ha : Q.R.Adequate) (m : ℕ)
    (p : ChartData N T k) :
    Q.adjustedFirst N T m p =
      angularField (2^m) k S.c p.1 + Q.noiseFirst N T m p.2 := by
  have hh : Q.fullFirst N T m (p.1,0) = _ := Q.first_interpolation hA ha m p.1
  rw [Q.adjustedFirst_eq]
  have he : Q.fullFirst N T m p =
      Q.fullFirst N T m (p.1,0) + Q.noiseFirst N T m p.2 := by
    change _ = _ + Q.fullFirst N T m (0,p.2)
    rw [← map_add]
    simp
  rw [he,hh]
  abel

namespace TaylorControl
variable {Q : ShellChart A k} (ht : Q.TaylorControl s C a)
include ht

theorem fullFirst_le (m : ℕ) (p : ChartData N T k) :
    ‖Q.fullFirst N T m p‖ ≤ C * ‖p‖ :=
  (fullAngles_bound _).trans (((Q.firstAngle N T m (commonCube N T)).le_opNorm p).trans
    (mul_le_mul_of_nonneg_right (ht.jets N T _ _).1 (norm_nonneg _)))

theorem fullSecond_le (m : ℕ) (p q : ChartData N T k) :
    ‖Q.fullSecond N T m p q‖ ≤ C * ‖p‖ * ‖q‖ :=
  (fullAngles_bound _).trans (((Q.secondAngle N T m (commonCube N T)).le_opNorm₂ p q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ht.jets N T _ _).2 (norm_nonneg _))
      (norm_nonneg _)))

theorem firstTriple_le (hg : GaugeControl k S.c μ G) (m : ℕ)
    (p : ChartData N T k) (e : OutputBond N T k) :
    ‖Q.firstTriple N T m e p‖ ≤ max C G * ‖p‖ := by
  have hh (x : Site) : ‖linearGauge (2^m) k S.c p.1 x‖ ≤ max C G * ‖p‖ :=
    (hg.size N T _ (by positivity) _ x).trans (mul_le_mul (le_max_right ..) (norm_fst_le p)
      (norm_nonneg _) (hg.nonneg.trans (le_max_right ..)))
  rw [Q.firstTriple_apply,edgeTriple,Prod.norm_def,Prod.norm_def]
  exact max_le (hh _) (max_le ((colorAt_bound _ _).trans ((ht.fullFirst_le m p).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))) (hh _))

end TaylorControl
end KS.Tile.ShellChart
