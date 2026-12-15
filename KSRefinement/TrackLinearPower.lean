import KSRefinement.TrackPulse
import KSRefinement.TrackSquareLimit

/-!
# Site normalization of the tangent action

At the microscopic scale the half-open cell has one vertex. Both
outgoing velocities have weight 1/(2c) and the spatial curl has
weight c/2 in the real-coordinate action.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real Filter Topology Set Finset Function Grid Smooth
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U W : SpaceTime N T} {V : SpaceTime M P}
  {z : Point N T} {y : Point M P}
  {c r s t A B C D R η : ℝ} {l n : ℕ}
open Tile Tile.ShellChart Decay
open Axial (LogField edgeL edgeL_le angles_small)
open SlabTime (Curve Short)
variable {i : ℕ} {x : LogField}

theorem unit_assigned (c : ℝ) (B : Cover.Field) :
    SlabTime.assigned 1 c 0 B = SlabTime.power c (SlabTime.signal 1 c B 0) := by
  have ha (x : Fiber.Alias 1) : Cover.anchor x = 0 := by
    funext j
    simp [Cover.anchor]
  simp [SlabTime.assigned,SlabTime.cube,SlabTime.site,ha,Fiber.Alias]

theorem wave_value (hc : Short c) (x : LogField) (i : ℕ) :
    linearAction c (position (logX i x) (waves i c x)) (waves i c x) 0 =
      ∑ a, SlabTime.assigned 1 c 0 (Flat.channel (periodicProbe i x) a) := by
  let B (a : Fin 3) := SlabTime.signal 1 c (Flat.channel (periodicProbe i x) a) 0
  let E (d : Fin 3) := ∑ a, SlabTime.kinetic (B a d)
  have hz : site (0 : Point (i+1) (i+1)) = 0 := by
    simp [site]
    exact Cover.point_eta 0
  have he (d : Fin 3) : 4 * lengthSquare (encode (pulse c x (0:SlicePoint i) d)) = E d := by
    rw [lengthSquare,encode_kinetic]
    have h₀ : site ((0:ZMod (i+1)),(0:SlicePoint i)) = 0 := hz
    simp only [pulse,h₀,E,B]
  have hp : 2*c * (∑ a, SlabTime.power c (B a)) = E 1 + E 2 + c^2 * E 0 := by
    rw [mul_sum]
    simp only [SlabTime.power_eq hc.1,E,sum_add_distrib,← mul_sum]
  simp only [unit_assigned]
  rw [linearAction,wave_flux hc,Fin.sum_univ_two]
  change 2/c * (lengthSquare (encode (pulse c x (0:SlicePoint i) 1)) +
    lengthSquare (encode (pulse c x (0:SlicePoint i) 2))) +
    2*c * lengthSquare (encode (pulse c x (0:SlicePoint i) 0)) = ∑ a, SlabTime.power c (B a)
  rw [← he 1,← he 2,← he 0] at hp
  have h := hc.1
  apply mul_left_cancel₀ (by positivity : 2*c ≠ 0)
  rw [hp]
  field_simp
  ring

end KS.Microscopic.Path
