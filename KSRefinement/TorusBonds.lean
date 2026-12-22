import KSRefinement.LinkChart
import KSRefinement.VertexSide

/-!
# Exact oriented edge permutations for the periodic field
-/

noncomputable section
namespace KS.Torus
open Wilson Grid Cover RP MeasureTheory Function

abbrev Bond (N T : ℕ) := Point N T × Fin 3

def chart (N T : ℕ) : Chart (SpaceTime N T) (Bond N T) where
  read U e := oriented U e.1 e.2
  pack V := Grid.pack (curry V)
  cont := continuous_pi fun e =>
    (continuous_apply _).comp ((continuous_apply _).comp continuous_oriented)
  cont_back := continuous_pack.comp (continuous_pi fun _ => continuous_pi fun _ =>
    continuous_apply _)
  read_pack V := by funext e; simp [oriented_pack]
  pack_read U := pack_oriented U
  mul U V := by
    funext e
    rcases e with ⟨x,i⟩
    fin_cases i <;> rfl

variable {N T : ℕ} (P : Plane)

def depth (i : Fin 3) : ℤ := if i = P.dir then 1 else 0
def sendLink (e : Bond N T) : Bond N T := (P.send (depth P e.2) e.1,e.2)
def inside (e : Bond N T) : Prop :=
  if e.2 = P.dir then side P e.1 = true else closedSide P e.1

variable [NeZero N] [NeZero T]

theorem inside_cover (h : EvenSizes N T) (e : Bond N T) :
    inside P e ∨ inside P (sendLink P e) := by
  by_cases hi : e.2 = P.dir
  · simp only [inside,sendLink,depth,ite_eq_left hi,side_flip _ h]
    cases side P e.1 <;> simp
  simp only [inside,sendLink,depth,ite_eq_right hi]
  exact closed_cover P h _

theorem bond_boundary (h : EvenSizes N T) {e : Bond N T}
    (hl : inside P e) (hr : inside P (sendLink P e)) :
    sendLink P e = e ∧ e.2 ≠ P.dir := by
  by_cases hi : e.2 = P.dir
  · simp only [inside,sendLink,depth,ite_eq_left hi,side_flip _ h] at hl hr
    simp [hl] at hr
  simp only [inside,sendLink,depth,ite_eq_right hi] at hl hr
  refine ⟨?_,hi⟩
  rw [sendLink,depth,ite_eq_right hi,closed_fixed _ h hl hr]

def bondCut (h : EvenSizes N T) : RP.Cut (Bond N T) where
  σ := sendLink P
  twice _ := Prod.ext (P.send_twice _ _) rfl
  rev e := e.2 = P.dir
  back _ := Iff.rfl
  side := inside P
  boundary _ := bond_boundary P h

def gridMirror (h : EvenSizes N T) : Mirror (SpaceTime N T) :=
  (chart N T).mirror (bondCut P h)

omit [NeZero N] [NeZero T] in
theorem point_box (x : Site) : P.point x = P.box 0 x := by
  funext i
  rw [Plane.box_apply,Plane.point_apply,sub_zero]

omit [NeZero N] [NeZero T] in
theorem point_step (x : Site) : P.point (step x P.dir) = P.box 1 x := by
  funext i
  rw [Plane.point_apply,Plane.box_apply]
  by_cases hi : i = P.dir
  · subst i; rw [ite_eq_left rfl,ite_eq_left rfl,step_dir]; ring
  rw [ite_eq_right hi,ite_eq_right hi,step_other _ hi]

omit [NeZero N] [NeZero T] in
theorem onGrid_apply (U : SpaceTime N T) (x : Point N T) (i : Fin 3) :
    oriented (P.onGrid U) x i = if i = P.dir then (oriented U (P.send 1 x) i)⁻¹
      else oriented U (P.send 0 x) i := by
  rw [Plane.onGrid,sample,oriented_pack,Plane.reflect_apply]
  by_cases hi : i = P.dir
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,point_step]
    rfl
  rw [ite_eq_right hi,ite_eq_right hi,point_box]
  rfl

theorem grid_action (h : EvenSizes N T) : (gridMirror P h).θ = P.onGrid := by
  funext U
  apply (chart N T).inj
  rw [gridMirror,Chart.read_reflect]
  funext e
  rcases e with ⟨x,i⟩
  by_cases hi : i = P.dir <;>
    simp only [RP.Cut.reflect,RP.Cut.flip,bondCut,chart,sendLink,depth,onGrid_apply,hi,
      ite_true,ite_false]

theorem grid_rel (h : EvenSizes N T) (hs : 4 ≤ Grid.length N T P.dir)
    (U V : SpaceTime N T) (hr : (gridMirror P h).rel U V) :
    Binary.Agree (P.zone N T) (lift U) (lift V) := by
  intro x i hx hy
  apply hr (project N T x,i)
  change inside P (project N T x,i)
  by_cases hi : i = P.dir
  · subst i
    simp only [inside,ite_true]
    exact zone_normal P h hs hx hy
  simp only [inside,ite_eq_right hi]
  exact zone_closed P h hx

end KS.Torus
