import KSRefinement.TorusBonds
import KSRefinement.ReflectionLimit

/-!
# Coordinates of the field and the reflection on time slices
-/

noncomputable section
namespace KS.Torus
open Grid RP Wilson Function MeasureTheory

set_option synthInstance.maxSize 1024

variable {N T : ℕ} (P : Plane)

def move {M : ℕ} (i : Fin 3) (b : ℤ) (u : ZMod M) :=
  if i = P.dir then ((2*P.atCoord-b:ℤ) : ZMod M) - u else u

def loc (b : ℤ) (x : Vertex N) := (move P 1 b x.1,move P 2 b x.2)

theorem next_time (t : ZMod T) (x : Vertex N) : next (t,x) 0 = (t+1,x) := by
  simp [next,direction,Prod.mk_add_mk]

theorem next_space (t : ZMod T) (x : Vertex N) (i : Fin 2) :
    next (t,x) i.succ = (t,x + axis i) := by
  fin_cases i <;> simp [next,direction,axis,Prod.mk_add_mk]

theorem oriented_space (U : SpaceTime N T) (t : ZMod T) (x : Vertex N) (i : Fin 2) :
    oriented U (t,x) i.succ = U.1 t x i := by fin_cases i <;> rfl

theorem oriented_time (U : SpaceTime N T) (t : ZMod T) (x : Vertex N) :
    oriented U (t,x) 0 = U.2 t x := rfl

variable [NeZero N] [NeZero T]

theorem product_left (N T : ℕ) [NeZero N] [NeZero T] :
    (productHaar N T).IsMulLeftInvariant := by
  rw [Projection.productHaar_eq]
  haveI : (Projection.spatialHaar N T).IsMulLeftInvariant := by
    haveI : (Projection.configHaar N).IsMulLeftInvariant := Parseval.spatial_left N
    unfold Projection.spatialHaar
    infer_instance
  haveI : (Projection.temporalHaar N T).IsMulLeftInvariant := by
    unfold Projection.temporalHaar
    infer_instance
  infer_instance

def gridGlue (h : EvenSizes N T) : Glue (gridMirror P h) (productHaar N T) := by
  letI := product_left N T
  exact (chart N T).glue (productHaar N T) (bondCut P h)

theorem send_pair (b : ℤ) (t : ZMod T) (x : Vertex N) :
    P.send b (t,x) = (move P 0 b t, loc P b x) := by
  apply Prod.ext
  · change ((P.box b (site (t,x)) 0 : ℤ) : ZMod T) = _
    rw [Plane.box_apply]
    change (((if (0:Fin 3) = P.dir then 2*P.atCoord-t.val-b else (t.val:ℤ)):ℤ):ZMod T) = _
    by_cases he : (0:Fin 3) = P.dir <;> simp [move,he]
    ring
  apply Prod.ext
  · change ((P.box b (site (t,x)) 1 : ℤ) : ZMod N) = _
    rw [Plane.box_apply]
    change (((if (1:Fin 3) = P.dir then 2*P.atCoord-x.1.val-b else (x.1.val:ℤ)):ℤ):ZMod N) = _
    by_cases he : (1:Fin 3) = P.dir <;> simp [move,loc,he]
    ring
  change ((P.box b (site (t,x)) 2 : ℤ) : ZMod N) = _
  rw [Plane.box_apply]
  change (((if (2:Fin 3) = P.dir then 2*P.atCoord-x.2.val-b else (x.2.val:ℤ)):ℤ):ZMod N) = _
  by_cases he : (2:Fin 3) = P.dir <;> simp [move,loc,he]
  ring

omit [NeZero N] in
theorem move_twice {M : ℕ} (i : Fin 3) (b : ℤ) (t : ZMod M) :
    move P i b (move P i b t) = t := by
  unfold move
  split <;> simp

omit [NeZero N] [NeZero T] in
theorem loc_twice (b : ℤ) (x : Vertex N) : loc P b (loc P b x) = x := by
  simp [loc,move_twice]

theorem field_rel (h : EvenSizes N T) (U V : SpaceTime N T) :
    (gridMirror P h).rel U V ↔ ∀ p i, inside P (p,i) → oriented U p i = oriented V p i :=
  ⟨fun r p i => r (p,i),fun r e => r e.1 e.2⟩

end KS.Torus
