import KSRefinement.AdjustedControl

/-!
# An angle representative on the orbit of the fine replay state

Readout first aligns the periods and fixes each tree. The inherited
coarse frame is constant on each cell. The new endpoint correction
can then be composed with both gauges on the actual fine lattice.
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
variable {M P : ℕ} [NeZero M] [NeZero P]

def RepresentsAngles (V : Links) (v : Target N T → ℝ) :=
  (∃ g : Frame, Period N T g ∧ lift (fromAngles v) = Axial.gauge g V) ∧
    coarseAngles N T (lift (fromAngles v)) = v

theorem carried_frame (hg : Period N T g) (hn : N*2^k = M) (ht : T*2^k = P)
    (V : SpaceTime M P) :
    ∃ f : Frame, Period (N*2^k) (T*2^k) f ∧
      lift (carried N T k g (alignedFree k hn ht V)) = Axial.gauge f (lift V) := by
  subst M P
  have hs : 0 < (2:ℕ)^k := by positivity
  let f := Cube.frame (2^k) (lift V)
  have hf : Period (N*2^k) (T*2^k) f := Cube.frame_period hs (repeats V)
  refine ⟨(g ∘ cell (2^k)) * f,?_,?_⟩
  · intro x y h
    exact congrArg₂ (· * ·) (hg _ _ (Cube.split hs h).1) (hf _ _ h)
  change lift (spacetimeGauge (extendFrame N T k g) (insertFree (takeFree (2^k) V))) = _
  rw [lift_extendFrame hg,reinsert hs (dvd_mul_left ..) (dvd_mul_left ..),
    grid_lift hs (dvd_mul_left ..) (dvd_mul_left ..),Cube.fixed,Binary.gauge_mul]

theorem AdjustedControl.replay {Q : ShellChart A k} (h : Q.AdjustedControl s C μ)
    (hg : Period N T g) (hn : N*2^k = M) (ht : T*2^k = P)
    (V : SpaceTime M P) (hp : ‖p‖ < s)
    (he : carried N T k g (alignedFree k hn ht V) =
      Q.restoration m (fromAngles p.1) p.2) :
    RepresentsAngles (lift V) (Q.adjusted m p) := by
  obtain ⟨hf,ha⟩ := h.frame _ _ m p hp
  obtain ⟨f,hf',hv⟩ := carried_frame hg hn ht V
  rw [← he,hv,Binary.gauge_mul] at hf
  exact ⟨⟨correction S k m p.1 * f,fun x y h =>
    congrArg₂ (· * ·) (correction_period S k m p.1 _ _ h) (hf' x y h),hf⟩,ha⟩

end KS.Tile.ShellChart
