import KSRefinement.ReconstructionTaylor
import KSRefinement.CarriedDraw
import KSRefinement.HardJacobian

/-!
# Identification with the field read by the physical replay

Reinserting the tree bonds places zeroes in the angle array. This
step has norm at most one, so the Taylor remainder holds for the
full oriented fine lattice with no dimension or scale loss.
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

def fullAngles (N T k : ℕ) [NeZero N] [NeZero T] :
    (Source N T k → ℝ) →L[ℝ] (Target (N*2^k) (T*2^k) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u e => array u (site e.1.1,e.1.2) e.2
      map_add' := by intro u v; funext e; rw [array_add]; rfl
      map_smul' := by intro t u; funext e; rw [array_smul]; rfl }
    1 (fun u => by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun e =>
        (norm_le_pi_norm _ e.2).trans (array_bound u (site e.1.1,e.1.2)))

theorem fullAngles_bound (x : Source N T k → ℝ) : ‖fullAngles N T k x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun e =>
    (norm_le_pi_norm _ e.2).trans (array_bound x (site e.1.1,e.1.2))

theorem restoration_background (m : ℕ) (U : SpaceTime N T) (v : Source N T k → ℝ) :
    lift (Q.restoration m U v) = background N T k (lift U) (Q.free m U v) := by
  change freeField k (linksAt (freeReference k (readB U)) (Q.free m U v)) = _
  rw [planted_field,readB,coarseField,(Torus.chart _ _).pack_read]

theorem restoration_angles (m : ℕ) (p : ChartData N T k) :
    coarseAngles (N*2^k) (T*2^k) (lift (Q.restoration m (fromAngles p.1) p.2)) =
      fullAngles N T k (Q.finiteAngles m p) := by
  funext e
  change angle (lift (Q.restoration m (fromAngles p.1) p.2) (site e.1.1,e.1.2)) e.2 =
    array (absoluteField (lift (fromAngles p.1)) (Q.free m (fromAngles p.1) p.2))
      (site e.1.1,e.1.2) e.2
  rw [Q.restoration_background,absolute_array (repeats _)]

theorem TaylorControl.restored {Q : ShellChart A k} {s C R : ℝ} {a : KernelCost}
    (ht : Q.TaylorControl s C a) (hu : ∀ e, gap (lift U e) < Chart.width/4)
    (hp : ‖(coarseAngles N T (lift U),x)‖ < s) (hr : 0 ≤ R)
    (hz : Box.Fits N T R) (hy : Box.Fits (i+1) (i+1) R) (m : ℕ) :
    let p := (coarseAngles N T (lift U),x)
    ‖coarseAngles (N*2^k) (T*2^k) (lift (Q.restoration m U x)) -
      fullAngles N T k (Q.linearAngle m i p) - fullAngles N T k (Q.quadraticAngle m i p)‖ ≤
        a.size * exp (-a.rate*R) + C * ‖p‖^3 := by
  intro p
  have he := Q.restoration_angles m p
  have hx : fromAngles p.1 = U := fromAngles_read hu
  rw [hx] at he
  have hh := (fullAngles_bound _).trans (ht.error N T m i p hp R hr hz hy)
  rw [map_sub,map_sub,← he] at hh
  exact hh

end KS.Tile.ShellChart
