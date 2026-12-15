import KSRefinement.TrackSignals
import KSRefinement.TrackMaxwell

/-!
# The Maxwell superposition solves the tangent problem

The scale-one signal supplies both electric components and the curl
of the interpolated spatial field. Each link equation follows from
the pinned primitive in the same finite slice.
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
open SlabTime (asFlux asVelocity startFlux endVelocity)

def logX (i : ℕ) (x : LogField) : Frame (i+1) :=
  fun e => Cube.embed (logStart x e)

def logY (i : ℕ) (x : LogField) : Frame (i+1) :=
  fun e => Cube.embed (logEnd x e)

def waves (i : ℕ) (c : ℝ) (x : LogField) : Motion (i+1) :=
  fun e => encode (electric c x e)

def electricCurl (c : ℝ) (x : LogField) (z : SlicePoint i) :=
  (electric c x (z + axis 0,1) - electric c x (z,1)) -
    (electric c x (z + axis 1,0) - electric c x (z,0))

def balanceTerm (c : ℝ) (x : LogField) (e : SliceEdge i) :=
  if e.2 = 0 then pulse c x e.1 0 - pulse c x (e.1-axis 1) 0
  else pulse c x (e.1-axis 0) 0 - pulse c x e.1 0

theorem pulse_flux (hc : Short c) (x : LogField) (z : SlicePoint i) (a : Fin 3) :
    pulse c x z 0 a = SlabTime.constant (startCurl x z a) +
      SlabTime.J (electricCurl c x z a) := by
  have h := congrFun (SlabTime.unit_law hc (probe_channel (periodicProbe i x) a)).spatial
    (site ((0:ZMod (i+1)),z))
  simp only [asFlux,SlabTime.field,Pi.add_apply,startFlux,SlabTime.integrate,SlabTime.curl,
    asVelocity,spatial_data] at h
  rw [show (1:Fin 3) = (0:Fin 2).succ from rfl,show (2:Fin 3) = (1:Fin 2).succ from rfl,
    pulse_next hc x a z 0,pulse_next hc x a z 1] at h
  exact h

theorem pulse_electric (hc : Short c) (x : LogField) (e : SliceEdge i) (a : Fin 3) :
    electric c x e a = SlabTime.constant ((logEnd x e - logStart x e) a) +
      SlabTime.pin ((c^2 • balanceTerm c x e) a) := by
  rcases e with ⟨z,j⟩
  have h := congrFun (SlabTime.unit_law hc (probe_channel (periodicProbe i x) a)).electric
    (site ((0:ZMod (i+1)),z))
  simp only [asVelocity,endVelocity,Pi.add_apply,SlabTime.correction,SlabTime.adjoint,asFlux,
    Prod.mk_add_mk,Prod.mk.injEq] at h
  rw [show (1:Fin 3) = (0:Fin 2).succ from rfl,show (2:Fin 3) = (1:Fin 2).succ from rfl] at h
  simp only [Pi.smul_apply,SlabTime.pin_smul]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · have h₁ := h.1
    rw [temporal_data x a z 0,pulse_back hc x a z 1] at h₁
    exact h₁
  have h₂ := h.2
  rw [temporal_data x a z 1,pulse_back hc x a z 0] at h₂
  exact h₂

theorem wave_flux (hc : Short c) (x : LogField) (z : SlicePoint i) :
    linearCurl (position (logX i x) (waves i c x)) z = encode (pulse c x z 0) := by
  rw [show pulse c x z 0 = (fun a => SlabTime.constant (startCurl x z a)) +
    (fun a => SlabTime.J (electricCurl c x z a)) from funext (pulse_flux hc x z)]
  rw [map_add,encode_flat,encode_J]
  simp only [linearCurl,position,Pi.add_apply,fix_eq,int_eq,logX,waves,startCurl,electricCurl,
    map_add,map_sub]
  abel

theorem wave_force (hc : Short c) (x : LogField) (e : SliceEdge i) :
    linearForce (position (logX i x) (waves i c x)) e = encode (balanceTerm c x e) := by
  rcases e with ⟨z,j⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [linearForce_zero,wave_flux hc,wave_flux hc,← map_sub]; rfl
  rw [linearForce_one,wave_flux hc,wave_flux hc,← map_sub]; rfl

theorem wave_maxwell (hc : Short c) (x : LogField) (i : ℕ) :
    Maxwell c (logX i x) (logY i x) (waves i c x) := by
  constructor
  · intro e
    have hf : star (flat (logX i x e)) = -flat (logX i x e) :=
      ContinuousMap.ext fun _ => Cube.embed_skew _
    rw [position,Pi.add_apply,fix_eq,int_eq,star_add,hf,waves,← encode_J,encode_skew,neg_add]
  intro e
  rw [wave_force hc,waves,show electric c x e =
    (fun a => SlabTime.constant ((logEnd x e - logStart x e) a)) +
    (fun a => SlabTime.pin ((c^2 • balanceTerm c x e) a)) from funext (pulse_electric hc x e)]
  rw [map_add,encode_flat,encode_pin,map_sub Cube.embed,map_smul encode]
  rfl

end KS.Microscopic.Path
