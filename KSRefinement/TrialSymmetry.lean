import KSRefinement.LoopProjection

/-!
# The color symmetry needed to remove the Haar average

A single common conjugation at the root suffices for each coefficient.
It implies invariance under all local changes of frame. Continuity alone
does not imply this symmetry.
-/
noncomputable section
namespace KS
open Axial Cover Block Trial Iteration Finset Cube Grid Wilson Real MeasureTheory
open scoped Classical
local instance : Fintype (Degree 5) := Fintype.ofFinite _

namespace Axial

theorem density_frame {k : ℕ} (μ : ℝ) (v : Rooted.Coeff Component k) (z : Site)
    (g : Frame) (U : Links) :
    density μ v z (Axial.gauge g U) = density μ v z (Axial.gauge (fun _ => g z) U) := by
  apply tsum_congr
  intro x
  have he : monomial z x (Axial.gauge g U) =
      monomial z x (Axial.gauge (fun _ => g z) U) := by
    simp only [monomial,color,loop_gauge]
  change _ * monomial z x (Axial.gauge g U) = _ * monomial z x (Axial.gauge (fun _ => g z) U)
  rw [he]

end Axial
namespace Trial

def ColorInvariant (μ : ℝ) (v : Jets) : Prop :=
  ∀ (d : Degree 5) (z : Site) (a : SU2) (U : Links),
    density μ (v d) z (Axial.gauge (fun _ => a) U) = density μ (v d) z U

namespace ColorInvariant
variable {μ : ℝ} {v : Jets} (h : ColorInvariant μ v)
include h

theorem gauge (d : Degree 5) (z : Site) (g : Frame) (U : Links) :
    density μ (v d) z (Axial.gauge g U) = density μ (v d) z U :=
  (density_frame _ _ _ g _).trans (h d z (g z) U)

theorem loop (j : ℕ) : ColorInvariant μ (loopJet v j) := by
  intro d z a U
  rw [loopJet_density,loopJet_density,h d z a U]

theorem action {N T : ℕ} [NeZero N] [NeZero T] (t : ℝ) (U : SpaceTime N T) (g : Frames N T) :
    Trial.action μ t (spacetimeGauge g U) v = Trial.action μ t U v := by
  simp only [Trial.action,Grid.lift_gauge,root,h.gauge]

theorem tree (N T k : ℕ) [NeZero N] [NeZero T] (t : ℝ) (u : Flat.Fine N T k → SU2) :
    Flat.trialFree N T k μ t v u = exp (-Trial.action μ t (insertFree u) v) := by
  have hs : 0 < (2:ℕ)^k := by positivity
  have hn : 2^k ∣ N*2^k := dvd_mul_left _ _
  have ht : 2^k ∣ T*2^k := dvd_mul_left _ _
  have he (y : TreeLinks (N*2^k) (T*2^k) (2^k)) :
      Trial.action μ t (restore (y,u)) v = Trial.action μ t (insertFree u) v := by
    rw [← h.action t _ (gridFrame (2^k) (restore (y,u))),← grid_gauge hs hn ht,
      restore_fixed hs hn ht]
  simp [Flat.trialFree,treeWeight,he,integral_const,Measure.real_def]

theorem log_tree {N T k : ℕ} [NeZero N] [NeZero T] {t : ℝ} (ht : 0 < t)
    (B : Torus.Bond N T → SU2) (x : Flat.Source N T k → ℝ) :
    log (Flat.trialFree N T k μ t v (linksAt (Flat.freeReference k B) x)) =
      -Flat.rootedTotal N T k μ t v (Flat.background N T k (Flat.coarseField B) x)/t := by
  rw [h.tree,log_exp,← Flat.planted_field]
  unfold Flat.freeField Flat.rootedTotal
  rw [← split_polynomial,polynomial_pos ht,neg_div,mul_div_cancel_left₀ _ ht.ne']

end ColorInvariant
end Trial
end KS
