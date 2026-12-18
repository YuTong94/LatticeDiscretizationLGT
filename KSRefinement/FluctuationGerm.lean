import KSRefinement.SliceGerm

/-!
# Cancellation of the strictly earlier fluctuation terms

Equality of the earlier tensors gives equality of the tilted functions
near zero Morse displacement for every strictly earlier loop. The first
pair assignment uses just their local gradients. The zero loop of the
fluctuation is the Jacobian term treated separately.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Rooted Iteration
open Cover (Component Site)
variable {W : Schedule} {B : Interaction W} (P : ShellChart B k) {i : ℕ}

open Decay Cube
variable {U : SpaceTime N T} {d : Degree 5}


local instance : Fintype (Degree 5) := Fintype.ofFinite _

def EarlierLayers (A : Interaction S) (B : Interaction W) (m l : ℕ) :=
  ∀ e : Degree 5, e.ell < l →
    SameTensor Cover.radius S.μ W.μ (A.atRatio m e) (B.atRatio m e)

theorem same_layer (h : EarlierLayers A B m n) {l : ℕ} (hl : l < n) (z : Site) (V : Links) :
    layer S.μ (A.atRatio m) l z V = layer W.μ (B.atRatio m) l z V := by
  unfold layer scaledRoot
  refine sum_congr rfl fun e _ => ?_
  rw [loopJet_density,loopJet_density]
  by_cases he : e.ell = l
  · rw [(h e (he ▸ hl)).density S.positive W.positive]
  rw [ite_eq_right he,ite_eq_right he]

namespace SameSlice
variable {Q : ShellChart A k} {P : ShellChart B k} (h : Q.SameSlice P m U)
include h

theorem costs :
    Q.R.jacobianCost (readB U) Q.d (Q.energy m U) (Q.center m U) =ᶠ[𝓝 (Q.center m U)]
    P.R.jacobianCost (readB U) P.d (P.energy m U) (P.center m U) := by
  have ht : Tendsto (fun y => y-Q.center m U) (𝓝 (Q.center m U)) (𝓝 0) := by
    simpa only [sub_self] using! ((tendsto_id (α := Source N T k → ℝ)
      (x := 𝓝 (Q.center m U))).sub (tendsto_const_nhds (x := Q.center m U)))
  have he := Q.R.valid.size.box.jac_eq P.R.valid.size.box
  filter_upwards [h.solve,ht.eventually (det_germ h.energy)] with y hy hd
  unfold solution at hy
  simp only [Radii.jacobianCost,← h.origin,hy,hd,arrayJac,he]

theorem inherit {j : ℕ} (he : EarlierLayers A B m (n+1)) (hj : j < n) :
    inherited k (readB U) Q.d S.μ (A.atRatio m) j =ᶠ[𝓝 (Q.center m U)]
    inherited k (readB U) P.d W.μ (B.atRatio m) j := by
  filter_upwards [h.solve] with y hy
  unfold inherited rootedTotal
  refine sum_congr rfl fun z _ => ?_
  change layer _ _ _ _ (background _ _ _ _ (Q.solution U y)) =
    layer _ _ _ _ (background _ _ _ _ (P.solution U y))
  rw [hy]
  exact same_layer he (Nat.succ_lt_succ hj) _ _

theorem tilts {j : ℕ} (he : EarlierLayers A B m (n+1)) (hj : j < n) :
    Q.tilt m U j =ᶠ[𝓝 0] P.tilt m U j := by
  have ht := Q.input_limit h.left m
  filter_upwards [h.inputs,ht.eventually h.costs,ht.eventually (h.inherit he hj)] with y hy hc hi
  change Q.R.localTilt (readB U) Q.d (Q.energy m U) (Q.center m U) S.μ (A.atRatio m) j
    (Q.input m U y) = P.R.localTilt (readB U) P.d (P.energy m U) (P.center m U) W.μ
      (B.atRatio m) j (P.input m U y)
  rw [← hy,Radii.localTilt,Radii.localTilt,hc,hi]

theorem fluctuations (he : EarlierLayers A B m (n+1)) (z : Point N T) :
    Q.fluctuation m U n z = P.fluctuation m U n z := by
  rw [fluctuation,fluctuation]
  split
  · exact h.jacobian z
  exact Shell.loopSource_congr _ (fun _ hj => Shell.SameGradient.of_eq (h.tilts he hj)) _

theorem positive_difference (he : EarlierLayers A B m (n+1)) (z : Point N T) :
    P.stationaryAssignment.outputRoot m U z (n+1) - Q.stationaryAssignment.outputRoot m U z (n+1) =
      ((2:ℝ)^k)⁻¹ ^ n * collectAt (coarseRoot N T k) (fun a =>
        layer W.μ (B.atRatio m) (n+1) (site a) (Q.fieldAtMin m U) -
        layer S.μ (A.atRatio m) (n+1) (site a) (Q.fieldAtMin m U)) z := by
  rw [stationaryAssignment,stationaryAssignment,compensated_succ,compensated_succ,
    outputRoot,outputRoot,h.fluctuations he,← mul_sub,add_sub_add_right_eq_sub,
    inheritedRoot,inheritedRoot,oldRoot,oldRoot,← h.field,collect_sub]
  rfl

end SameSlice
end KS.Tile.ShellChart
