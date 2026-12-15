import KSRefinement.ReconstructionTangent
import KSRefinement.RepeatedSum
import KSRefinement.AngularMove
import KSRefinement.ExceptionalCell

/-!
# Reading the Gaussian lift on a common multiple of the periods

When the cube side is a multiple of each physical period, each
direction in the comparison problem is an exact translate of the
physical periodic direction. This identifies the derivative without
differentiating an approximation error.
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

theorem sample_pull_period (hn : N ∣ i+1) (ht : T ∣ i+1) (z : Point N T)
    (v : Target N T → ℝ) (d : Fin 3) :
    liftGrid (channel (sampleAngles i (pullCoarse z v)) d) =
      Flat.move (site z) (liftGrid (channel v d)) := by
  funext e
  rcases e with ⟨x,j⟩
  have he := project_down hn ht (project_signed (project (i+1) (i+1) x))
  change v ((z + project N T (signedSite (project (i+1) (i+1) x)),j),d) =
    v ((project N T (site z + x),j),d)
  rw [he,project_add,project_site]

theorem central_project (hn : N ∣ i+1) (ht : T ∣ i+1) (e : Source N T k) :
    project (N*2^k) (T*2^k)
      ((2^k:ℕ) • site (pairRoot N T k e) + site (centralAxis i e).1.val.1) =
      e.1.val.1 := by
  let x := e.1.val.1
  have hp : (centralAxis i e).1.val.1 =
      project ((i+1)*2^k) ((i+1)*2^k) (residueAt k x) := by
    change copyFine k (coarseRoot N T k x) (0 : Point (i+1) (i+1)) x = _
    rw [copyFine,copy_center,Box.place,Layout.site_zero,smul_zero,zero_add]
  have he := project_down (Nat.mul_dvd_mul hn (dvd_refl (2^k)))
    (Nat.mul_dvd_mul ht (dvd_refl (2^k))) ((project_site (centralAxis i e).1.val.1).trans hp)
  rw [project_add,he,← project_add]
  exact place_self x

theorem first_commensurate (hA : A.Regular) (ha : Q.R.Adequate)
    (hn : N ∣ i+1) (ht : T ∣ i+1) (m : ℕ) (v : Target N T → ℝ) :
    Q.firstAngle N T m i (v,0) = gaussLift (2^m) k S.c v := by
  funext e
  let a := channel v e.2
  have hp := lift_periodic a
  have hc := S.short.1
  have hM : 0 < (2:ℕ)^m := by positivity
  have hs : 0 < (2:ℕ)^k := by positivity
  have hg := hp.restore (Block.angular_periodic hc hM hs hp.bounded hp)
  rw [Q.first_background hA ha]
  unfold tangentMinimum gaussLift channels gaussUp readFree readGrid
  rw [sample_pull_period hn ht,show (centralAxis i e).2 = e.2 from rfl,angular_move hc hM hs hp.bounded,restore_move,move_apply]
  exact hg _ _ ((central_project hn ht e).trans (project_site _).symm) _

end KS.Tile.ShellChart
