import KSRefinement.ParameterMinimum
import KSRefinement.PeriodicIdentification

/-!
# The actual stationary center with varying background

The inverse bound comes from the spectrum of the constrained Hessian.
The only derivative premise concerns the joint energy, with independent
background and slice arguments.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

def centerCost (Q : ShellChart A k) (n : ℕ) (s D : ℝ) :=
  implicitCost D (max s Q.d.a) (Q.d.W / (Q.d.b/2)) n

theorem parameter_center {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (V : E → SpaceTime N T) {x : E} (hx : ‖x‖ ≤ s) (h : ∀ᶠ y in 𝓝 x, Q.near (V y))
    (hp : AtBound (n+2) (fun p : E × (Source N T k → ℝ) => Q.energy m (V p.1) p.2)
      (x,Q.center m (V x)) D) :
    AtBound (n+1) (fun y => Q.center m (V y)) x (Q.centerCost (n+1) s D) := by
  letI := fineMetric N T k
  have hv := (Q.center_control h.self_of_nhds m).1
  have hs := hv.point _ (hv.minimum.interior.le.trans (by linarith [Q.d.radius]))
  exact minimum_bound (f := fun y => Q.center m (V y)) hp
    (h.mono (fun _ hy => (Q.center_control hy m).1.minimum)) hs.2.1 Q.d.rate.le
    Q.d.numerator Q.d.gap hx

def cubeInput (i : ℕ) (x : LogField) : SpaceTime (i+1) (i+1) := Box.periodic 0 (angles x)

abbrev CubeSlice (i k : ℕ) := Source (i+1) (i+1) k → ℝ

def cubeEnergy (m i : ℕ) (p : LogField × CubeSlice i k) := Q.energy m (cubeInput i p.1) p.2

def cubeCenter (m i : ℕ) (x : LogField) := Q.center m (cubeInput i x)

def EnergyBoundsOnCubes (n : ℕ) (s : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ m i x, ‖x‖ < s → AtBound n (Q.cubeEnergy m i) (x,Q.cubeCenter m i x) (u i)

theorem cube_near (i : ℕ) {x : LogField} (hx : ‖x‖ ≤ Q.P.σ/2/12) :
    Q.near (cubeInput i x) := (angles_small hx).regular 0

theorem center_majorant (hs : 0 < s) (hu : Subexponential u) (n : ℕ) :
    Subexponential (fun i => Q.centerCost n s (u i)) :=
  hu.implicitCost (Subexponential.const (hs.le.trans (le_max_left ..)))
    (Subexponential.const (div_nonneg Q.d.numerator.le (half_pos Q.d.gap).le)) n

theorem cube_center_bound (hs : s ≤ Q.P.σ/2/12) (he : Q.EnergyBoundsOnCubes (n+2) s u)
    (m i : ℕ) {x : LogField} (hx : ‖x‖ < s) :
    AtBound (n+1) (Q.cubeCenter m i) x (Q.centerCost (n+1) s (u i)) := by
  refine Q.parameter_center (m := m) (cubeInput i) hx.le ?_ (he m i x hx)
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with y hy
  exact Q.cube_near i (le_trans (le_of_lt hy) hs)

end KS.Tile.ShellChart
