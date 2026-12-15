import KSRefinement.ReconstructionTaylor
import KSRefinement.TiltFirstZero
import KSRefinement.PeriodicVariations

/-!
# Rotation of the tree-frame logarithms near the fluctuation origin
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

theorem FrameComparison.read_angles {Q : ShellChart A k} {a : SU2}
    (h : Q.FrameComparison m U W (fun _ => a)) :
    Q.readAngles m W ∘ (sourceSpin N T k (fun _ => a)).op =ᶠ[𝓝 0]
      (sourceSpin N T k (fun _ => a)).op ∘ Q.readAngles m U := by
  have he := h.change
  simp only [coarseField,readB,(Torus.chart _ _).pack_read] at he
  filter_upwards [h.free] with w hw
  apply array_injective
  simp only [Function.comp_apply,readAngles,sourceSpin,Rotation.color] at hw ⊢
  rw [array_spin h.periodic,absolute_array (repeats _),hw,
    absolute_array (repeats _),he,background_spin h.periodic]
  funext e
  simp only [Cube.action,Function.comp_apply,transport_angle,Axial.gauge]

def dataSpin (N T k : ℕ) [NeZero N] [NeZero T] (a : SU2) :
    ChartData N T k →L[ℝ] ChartData N T k :=
  ((targetSpin N T (fun _ => a)).op).prodMap (constantSpin N T k a)

theorem pullCoarse_spin (a : SU2) (z : Point N T) (v : Target N T → ℝ) :
    pullCoarse z ((targetSpin N T (fun _ => a)).op v) = spinField a (pullCoarse z v) := by
  rfl

theorem pullNoise_spin (a : SU2) (z : Point N T) (v : Source N T k → ℝ) :
    pullNoise z (constantSpin N T k a v) = spinField a (pullNoise z v) := by
  have hg : Period N T (fun _ => a) := fun _ _ _ => rfl
  apply lp.ext
  funext c
  change array (spin (fineFrame N T k (fun _ => a)) v) (liftNoise k z c) c.2 = _
  rw [array_spin hg]
  rfl

theorem noise_spin (a : SU2) (k : ℕ) (z : Point N T) (v : LogField) :
    Box.noise k z (spinField a v) = constantSpin N T k a (Box.noise k z v) := by
  rfl

theorem cubeInput_spin (a : SU2) (i : ℕ) (x : LogField) :
    lift (cubeInput i (spinField a x)) = Axial.gauge (fun _ => a) (lift (cubeInput i x)) := by
  funext e
  have he (d : Edge) : angles (spinField a x) d = transport a (angles x d) := rfl
  simp only [cubeInput,lift,periodic,oriented_pack,Axial.gauge,he,rotate_transport]

end KS.Tile.ShellChart
