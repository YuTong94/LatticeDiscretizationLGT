import KSRefinement.TorusSlices

/-!
# The induced cut on a spatial configuration
-/

noncomputable section
namespace KS.Torus
open Wilson Energy Grid RP MeasureTheory Function

def spatialChart (N : ℕ) : Chart (Config N) (Link N) where
  read U e := U e.1 e.2
  pack F := curry F
  cont := continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)
  cont_back := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  read_pack _ := rfl
  pack_read _ := rfl
  mul _ _ := rfl

variable {N T : ℕ} (P : Plane)

def reflected (e : Link N) : Link N := (loc P (depth P e.2.succ) e.1,e.2)
def spatialSide (T : ℕ) (e : Link N) := inside P (((0 : ZMod T),e.1),e.2.succ)

theorem space_time (hd : P.dir ≠ 0) (b : ℤ) (j : ZMod T) : move P 0 b j = j :=
  ite_eq_right (Ne.symm hd)

theorem space_color (hd : P.dir ≠ 0) (j k : ZMod T) (x : Vertex N) :
    side P (j,x) = side P (k,x) := by
  rcases (show P.dir = 1 ∨ P.dir = 2 by omega) with he|he <;> simp only [side,he] <;> rfl

variable [NeZero N] [NeZero T]

theorem space_send (hd : P.dir ≠ 0) (b : ℤ) (j : ZMod T) (x : Vertex N) :
    P.send b (j,x) = (j,loc P b x) := by rw [send_pair,space_time P hd]

theorem space_closed (hd : P.dir ≠ 0) (j k : ZMod T) (x : Vertex N) :
    closedSide P (j,x) ↔ closedSide P (k,x) := by
  simp only [closedSide,space_color P hd j k,space_send P hd,Prod.mk.injEq,true_and]

theorem spatial_side (hd : P.dir ≠ 0) (j : ZMod T) (x : Vertex N) (i : Fin 2) :
    spatialSide P T (x,i) ↔ inside P ((j,x),i.succ) := by
  by_cases hi : i.succ = P.dir
  · simp only [spatialSide,inside,ite_eq_left hi,space_color P hd 0 j]
  simp only [spatialSide,inside,ite_eq_right hi,space_closed P hd 0 j]

theorem spatial_cover (hd : P.dir ≠ 0) (h : EvenSizes N T) (e : Link N) :
    spatialSide P T e ∨ spatialSide P T (reflected P e) := by
  have hh := inside_cover P h (((0:ZMod T),e.1),e.2.succ)
  rw [sendLink,space_send P hd] at hh
  exact hh

def spatialCut (hd : P.dir ≠ 0) (h : EvenSizes N T) : RP.Cut (Link N) where
  σ := reflected P
  twice _ := Prod.ext (loc_twice _ _ _) rfl
  rev e := e.2.succ = P.dir
  back _ := Iff.rfl
  side := spatialSide P T
  boundary e hl hr := by
    let a : Bond N T := ((0,e.1),e.2.succ)
    have he : sendLink P a = ((0,(reflected P e).1),e.2.succ) := by
      rw [sendLink,space_send P hd]; rfl
    have h₁ := bond_boundary P h (e := a) hl (by rw [he]; exact hr)
    exact ⟨Prod.ext (congrArg (fun z => z.1.2) (he.symm.trans h₁.1)) rfl,h₁.2⟩

def spatialMirror (hd : P.dir ≠ 0) (h : EvenSizes N T) :=
  (spatialChart N).mirror (spatialCut P hd h)

def spatialGlue (hd : P.dir ≠ 0) (h : EvenSizes N T) :
    Glue (spatialMirror P hd h) (spatialHaar N) := by
  letI : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  letI := Parseval.spatial_left N
  exact (spatialChart N).glue _ _

theorem spatial_rel (hd : P.dir ≠ 0) (h : EvenSizes N T) (U V : Config N) :
    (spatialMirror P hd h).rel U V ↔ ∀ x i, spatialSide P T (x,i) → U x i = V x i :=
  ⟨fun r x i => r (x,i),fun r e => r e.1 e.2⟩

theorem spatial_apply (hd : P.dir ≠ 0) (h : EvenSizes N T) (U : Config N)
    (x : Vertex N) (i : Fin 2) :
    (spatialMirror P hd h).θ U x i = if i.succ = P.dir then (U (loc P 1 x) i)⁻¹
      else U (loc P 0 x) i := by
  by_cases hi : i.succ = P.dir <;>
    simp only [spatialMirror,Chart.mirror,spatialChart,curry,RP.Cut.reflect,RP.Cut.flip,
      spatialCut,reflected,depth,hi,ite_true,ite_false]

end KS.Torus
