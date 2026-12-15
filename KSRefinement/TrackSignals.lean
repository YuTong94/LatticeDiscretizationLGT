import KSRefinement.TrackPack

/-!
# Periodic Maxwell data in centered coordinates

The three angles at each bond are the logarithm field read at the
signed representative. Evaluate the universal signal at scale one
and express its equations in the finite spatial slice.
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

abbrev SlicePoint (i : ℕ) := Vertex (i+1)
abbrev SliceEdge (i : ℕ) := Link (i+1)

def logBond (x : LogField) (z : Point (i+1) (i+1)) (d : Fin 3) : Cube.Color :=
  Axial.angles x (Flat.signedSite z,d)

def logStart (x : LogField) (e : SliceEdge i) : Cube.Color :=
  logBond x (0,e.1) e.2.succ

def logEnd (x : LogField) (e : SliceEdge i) : Cube.Color :=
  logBond x (0,e.1) 0 + logBond x (1,e.1) e.2.succ - logBond x (0,e.1 + axis e.2) 0

def pulse (c : ℝ) (x : LogField) (z : SlicePoint i) (d : Fin 3) : Triple := fun a =>
  SlabTime.signal 1 c (Flat.channel (periodicProbe i x) a) (site ((0:ZMod (i+1)),z)) d

def electric (c : ℝ) (x : LogField) (e : SliceEdge i) := pulse c x e.1 e.2.succ

theorem periodic_log (x : LogField) (a : Fin 3) (y : Cover.Site) (d : Fin 3) :
    Flat.channel (periodicProbe i x) a (y,d) =
      logBond x (Grid.project (i+1) (i+1) y) d a := rfl

theorem pulse_eq (hc : Short c) (x : LogField) (a : Fin 3) {y : Cover.Site}
    {z : SlicePoint i} (he : Grid.project (i+1) (i+1) y = (0,z)) (d : Fin 3) :
    SlabTime.signal 1 c (Flat.channel (periodicProbe i x) a) y d = pulse c x z d a := by
  have hh := SlabTime.signal_periodic hc (by decide : 0 < 1) (periodic_channel i x a)
  simp only [mul_one] at hh
  exact congrFun (hh (he.trans (project_site _).symm)) d

theorem pulse_next (hc : Short c) (x : LogField) (a : Fin 3) (z : SlicePoint i)
    (j : Fin 2) (d : Fin 3) :
    SlabTime.signal 1 c (Flat.channel (periodicProbe i x) a)
      (Cover.step (site ((0:ZMod (i+1)),z)) j.succ) d = pulse c x (z+axis j) d a :=
  pulse_eq hc x a (by rw [← Torus.next_site,Torus.next_space]) d

theorem pulse_back (hc : Short c) (x : LogField) (a : Fin 3) (z : SlicePoint i)
    (j : Fin 2) (d : Fin 3) :
    SlabTime.signal 1 c (Flat.channel (periodicProbe i x) a)
      (SlabTime.back (site ((0:ZMod (i+1)),z)) j.succ) d = pulse c x (z-axis j) d a := by
  apply pulse_eq hc
  apply add_right_cancel (b := Grid.direction (i+1) (i+1) j.succ)
  rw [← project_step,SlabTime.step_back,project_site,← Torus.next,Torus.next_space,sub_add_cancel]

def startCurl (x : LogField) (z : SlicePoint i) :=
  logStart x (z,0) + logStart x (z+axis 0,1) - (logStart x (z,1) + logStart x (z+axis 1,0))

theorem spatial_data (x : LogField) (a : Fin 3) (z : SlicePoint i) :
    Block.scaledCurl 1 (Flat.channel (periodicProbe i x) a) 1 2 (site ((0:ZMod (i+1)),z)) =
      startCurl x z a := by
  simp only [Block.scaledCurl,Slab.derivative,Nat.cast_one,one_mul,periodic_log,project_site,
    ← Torus.next_site,show (1:Fin 3) = (0:Fin 2).succ from rfl,
    show (2:Fin 3) = (1:Fin 2).succ from rfl,Torus.next_space,startCurl,logStart,
    Pi.add_apply,Pi.sub_apply]
  ring

theorem temporal_data (x : LogField) (a : Fin 3) (z : SlicePoint i) (j : Fin 2) :
    Block.scaledCurl 1 (Flat.channel (periodicProbe i x) a) 0 j.succ
      (site ((0:ZMod (i+1)),z)) = (logEnd x (z,j) - logStart x (z,j)) a := by
  simp only [Block.scaledCurl,Slab.derivative,Nat.cast_one,one_mul,periodic_log,project_site,
    ← Torus.next_site,Torus.next_space,Torus.next_time,logEnd,logStart,zero_add,Pi.add_apply,
    Pi.sub_apply]
  ring

end KS.Microscopic.Path
