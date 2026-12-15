import KSRefinement.CommensurateCube
import KSRefinement.RestoredAngles

/-!
# First-order interpolation after the tree coordinates are reinserted

Use a single comparison size for all outputs. The linear change of
gauge is the same for the three colors and is periodic on the actual
rectangular lattice.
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

def commonCube (N T : ℕ) := 2 * N * T - 1

theorem commonCube_spec (N T : ℕ) [NeZero N] [NeZero T] :
    N ∣ commonCube N T + 1 ∧ T ∣ commonCube N T + 1 ∧ max N T ≤ commonCube N T := by
  have hn := NeZero.pos N
  have ht := NeZero.pos T
  have ha := Nat.mul_le_mul_left (2*N) ht
  have hb := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 2 hn)
  unfold commonCube
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*N*T)]
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,dvd_mul_left _ _,by omega⟩

def angularField (M k : ℕ) (c : ℝ) (v : Target N T → ℝ) :
    Target (N*2^k) (T*2^k) → ℝ := fun e =>
  Block.angular M (2^k) c (liftGrid (channel v e.2)) (site e.1.1,e.1.2)

def linearGauge (M k : ℕ) (c : ℝ) (v : Target N T → ℝ) (x : Site) : Color :=
  fun d => liftPotential k (Block.angular M (2^k) c (liftGrid (channel v d))) x

def angleGradient (N T : ℕ) (b : Site → Color) (e : Target N T) :=
  b (step (site e.1.1) e.1.2) e.2 - b (site e.1.1) e.2

theorem linearGauge_period {c : ℝ} {M : ℕ} (hc : 0 < c) (hM : 0 < M)
    (v : Target N T → ℝ) {x y : Site}
    (he : project (N*2^k) (T*2^k) x = project (N*2^k) (T*2^k) y) :
    linearGauge M k c v x = linearGauge M k c v y := by
  funext d
  have hp := lift_periodic (channel v d)
  exact liftPotential_period (Block.angular_periodic hc hM (by positivity) hp.bounded hp) he

theorem full_gaussLift {c : ℝ} {M : ℕ} (hc : 0 < c) (hM : 0 < M)
    (k : ℕ) (v : Target N T → ℝ) :
    fullAngles N T k (gaussLift M k c v) = angularField M k c v +
      angleGradient _ _ (linearGauge M k c v) := by
  funext e
  change array (gaussLift M k c v) (site e.1.1,e.1.2) e.2 = _
  rw [array_eq,gaussLift,channel_ch,extend_gaussUp hc hM,
    liftPotential_grad k (straight_angular hc hM k _)]
  rfl

theorem first_interpolation (hA : A.Regular) (ha : Q.R.Adequate)
    (m : ℕ) (v : Target N T → ℝ) :
    fullAngles N T k (Q.firstAngle N T m (commonCube N T) (v,0)) =
      angularField (2^m) k S.c v + angleGradient _ _ (linearGauge (2^m) k S.c v) := by
  obtain ⟨hn,ht,_⟩ := commonCube_spec N T
  rw [Q.first_commensurate hA ha hn ht]
  exact full_gaussLift S.short.1 (by positivity) k v

end KS.Tile.ShellChart
