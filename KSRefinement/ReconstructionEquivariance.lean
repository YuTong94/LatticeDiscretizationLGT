import KSRefinement.ReconstructionSpin
import KSRefinement.SeparateGerm

/-!
# Equivariance of each centered cubic approximation

The output component uses a cube whose origin is the parent cell.
The selected cube depends on the bond and is common to its three
colors. A single fiber germ suffices for each background.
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

theorem localAngles_apply (m i : ℕ) (p : ChartData N T k) (e : Source N T k) :
    Q.localAngles m i p e = Q.readAngles m (cubeInput i (pullCoarse (pairRoot N T k e) p.1))
      (Box.noise k 0 (pullNoise (pairRoot N T k e) p.2)) (centralAxis i e) := rfl

theorem local_spin_output (a : SU2) (m i : ℕ) (p : ChartData N T k) (e : Source N T k) :
    constantSpin N T k a (Q.localAngles m i p) e =
      constantSpin (i+1) (i+1) k a
        (Q.readAngles m (cubeInput i (pullCoarse (pairRoot N T k e) p.1))
          (Box.noise k 0 (pullNoise (pairRoot N T k e) p.2))) (centralAxis i e) := rfl

theorem local_spin_input (a : SU2) (m i : ℕ) (p : ChartData N T k) (e : Source N T k) :
    Q.localAngles m i (dataSpin N T k a p) e =
      Q.readAngles m (cubeInput i (spinField a (pullCoarse (pairRoot N T k e) p.1)))
        (constantSpin (i+1) (i+1) k a
          (Box.noise k 0 (pullNoise (pairRoot N T k e) p.2))) (centralAxis i e) := by
  rw [localAngles_apply]
  change Q.readAngles m (cubeInput i (pullCoarse _ ((targetSpin N T (fun _ => a)).op p.1)))
    (Box.noise k 0 (pullNoise _ (constantSpin N T k a p.2))) _ = _
  rw [pullCoarse_spin,pullNoise_spin,noise_spin]

theorem local_spin_germ (hc : ColorInvariant S.μ (A.atRatio m)) (a : SU2) (i : ℕ) :
    SeparateGerm (Q.localAngles m i ∘ dataSpin N T k a)
      (constantSpin N T k a ∘ Q.localAngles m i) := by
  obtain ⟨s,hs,h⟩ := Q.frame_radius
  have hs' : ‖(0 : Target N T → ℝ)‖ < s/12 := by rw [norm_zero]; positivity
  apply Eventually.mono (continuousAt_id.norm.eventually (gt_mem_nhds hs'))
  intro x hx
  have he (e : Source N T k) : ∀ᶠ w in 𝓝 (0:Source N T k → ℝ),
      Q.localAngles m i (dataSpin N T k a (x,w)) e =
        constantSpin N T k a (Q.localAngles m i (x,w)) e := by
    let z := pairRoot N T k e
    let b := pullCoarse z x
    have hu := (angles_small ((pullCoarse_norm z x).trans (le_of_lt hx))).regular
      (0 : Point (i+1) (i+1))
    have hh := h _ _ m hc (cubeInput i b) (cubeInput i (spinField a b)) (fun _ => a)
      hu (fun _ _ _ => rfl) (cubeInput_spin a i b)
    let M := fun w : Source N T k → ℝ =>
      Box.noise k (0 : Point (i+1) (i+1)) (pullNoise z w)
    have ht : Tendsto M (𝓝 0) (𝓝 0) := by
      have hv : Tendsto (fun w : Source N T k → ℝ => pullNoise z w) (𝓝 0) (𝓝 0) := by
        refine squeeze_zero_norm' (Eventually.of_forall fun w => pullNoise_norm z w) ?_
        simpa using (continuousAt_id (x := (0:Source N T k → ℝ))).norm.tendsto
      simpa only [Function.comp_def,map_zero] using
        ((Box.noise k (0 : Point (i+1) (i+1))).continuous.tendsto 0).comp hv
    filter_upwards [ht.eventually hh.read_angles] with w hw
    rw [local_spin_input,local_spin_output]
    exact congrFun hw (centralAxis i e)
  filter_upwards [eventually_all.mpr he] with y hy
  exact funext hy

end KS.Tile.ShellChart
