import KSRefinement.AxialControl
import KSRefinement.Euclidean

/-!
# Passing between periodic spacetime links and their infinite lifts

The zeroth coordinate is time. Temporal links have the same orientation
as the gauge transformation of the next spatial slice in the exact slab.
No path is shortened or discarded at a periodic boundary.
-/

noncomputable section
namespace KS.Grid
open Wilson Cover Axial

abbrev Point (N T : ℕ) := ZMod T × Wilson.Vertex N
abbrev Periodic (N T : ℕ) := Point N T → Fin 3 → SU2

variable {N T : ℕ}

def site (x : Point N T) := point (x.1.val : ℤ) x.2.1.val x.2.2.val

def project (N T : ℕ) (z : Site) : Point N T := (z 0, z 1, z 2)

def direction (N T : ℕ) (i : Fin 3) : Point N T :=
  ![(1,0,0),(0,1,0),(0,0,1)] i

theorem project_add (N T : ℕ) (x y : Site) :
    project N T (x+y) = project N T x + project N T y := by
  simp [project,Prod.mk_add_mk]

theorem project_step (N T : ℕ) (x : Site) (i : Fin 3) :
    project N T (step x i) = project N T x + direction N T i := by
  rw [step,project_add]
  congr 1
  have h : (0:Fin 3) ≠ 2 := by decide
  have h' : (1:Fin 3) ≠ 2 := by decide
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  all_goals norm_num [project,Pi.single_apply,direction,h,h',Ne.symm h,Ne.symm h']
  rfl

theorem project_site [NeZero N] [NeZero T] (x : Point N T) : project N T (site x) = x := by
  change (((x.1.val : ℤ) : ZMod T),((x.2.1.val : ℤ) : ZMod N),((x.2.2.val : ℤ) : ZMod N)) = _
  simp

def oriented (U : SpaceTime N T) : Periodic N T :=
  fun x => ![U.2 x.1 x.2,U.1 x.1 x.2 0,U.1 x.1 x.2 1]

def pack (U : Periodic N T) : SpaceTime N T :=
  (fun t x i => U (t,x) i.succ,fun t x => U (t,x) 0)

@[simp] theorem pack_oriented (U : SpaceTime N T) : pack (oriented U) = U := by
  apply Prod.ext
  · funext t x i
    fin_cases i <;> rfl
  rfl

@[simp] theorem oriented_pack (U : Periodic N T) : oriented (pack U) = U := by
  funext x i
  fin_cases i <;> rfl

def lift (U : SpaceTime N T) : Links := fun e => oriented U (project N T e.1) e.2

def sample (N T : ℕ) (U : Links) : SpaceTime N T := pack fun x i => U (site x,i)

theorem depends (U : SpaceTime N T) {x y : Site} (h : project N T x = project N T y)
    (i : Fin 3) : lift U (x,i) = lift U (y,i) := congrArg (fun p => oriented U p i) h

def Repeats (N T : ℕ) (U : Links) :=
  ∀ x y, project N T x = project N T y → ∀ i, U (x,i) = U (y,i)

theorem repeats (U : SpaceTime N T) : Repeats N T (lift U) := fun _ _ => depends U

theorem lift_sample [NeZero N] [NeZero T] {U : Links} (h : Repeats N T U) :
    lift (sample N T U) = U := by
  funext e
  rcases e with ⟨x,i⟩
  rw [lift,sample,oriented_pack]
  exact h _ _ (project_site _) _

@[simp] theorem sample_lift [NeZero N] [NeZero T] (U : SpaceTime N T) :
    sample N T (lift U) = U := by
  rw [sample]
  simp only [lift,project_site,pack_oriented]

theorem lift_injective [NeZero N] [NeZero T] :
    Function.Injective (lift (N := N) (T := T)) :=
  Function.LeftInverse.injective sample_lift

theorem continuous_oriented : Continuous (oriented (N := N) (T := T)) := by
  refine continuous_pi fun x => continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_apply x.2).comp ((continuous_apply x.1).comp continuous_snd)
  · exact (continuous_apply 0).comp
      ((continuous_apply x.2).comp ((continuous_apply x.1).comp continuous_fst))
  exact (continuous_apply 1).comp
    ((continuous_apply x.2).comp ((continuous_apply x.1).comp continuous_fst))

theorem continuous_pack : Continuous (pack (N := N) (T := T)) := by
  exact (continuous_pi fun t => continuous_pi fun x => continuous_pi fun i =>
    (continuous_apply i.succ).comp (continuous_apply (t,x))).prodMk
    (continuous_pi fun t => continuous_pi fun x =>
      (continuous_apply 0).comp (continuous_apply (t,x)))

theorem continuous_lift : Continuous (lift (N := N) (T := T)) :=
  continuous_pi fun e =>
    (continuous_apply e.2).comp ((continuous_apply (project N T e.1)).comp continuous_oriented)

theorem continuous_sample (N T : ℕ) : Continuous (sample N T) :=
  continuous_pack.comp (continuous_pi fun x => continuous_pi fun i => continuous_apply (site x,i))

theorem count (N T : ℕ) [NeZero N] [NeZero T] : Fintype.card (Point N T) = T*N*N := by
  simp [Point,Wilson.Vertex,Fintype.card_prod,ZMod.card,mul_assoc]

end KS.Grid
