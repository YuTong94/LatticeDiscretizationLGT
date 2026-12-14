import KSRefinement.VertexPlane

/-!
# Periodic descent of the reflected boxes and links

Divisibility of the difference in each coordinate characterizes the
fibers of the projection. All reflections used on the torus are induced
by integer planes of the unwrapped lattice.
-/

noncomputable section
namespace KS
open Cover Axial Binary Grid

namespace Grid
variable {N T : ℕ}

def length (N T : ℕ) (i : Fin 3) := if i = 0 then T else N

theorem length_mul (N T s : ℕ) (i : Fin 3) :
    length (N*s) (T*s) i = length N T i * s := by unfold length; split <;> rfl

theorem length_pos (N T : ℕ) [NeZero N] [NeZero T] (i : Fin 3) :
    0 < length N T i := by unfold length; split <;> exact NeZero.pos _

theorem mod_zero {x : Site} :
    project N T x = 0 ↔ ∀ i, (length N T i:ℤ) ∣ x i := by
  constructor
  · intro h i
    fin_cases i
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp (congrArg Prod.fst h)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (congrArg (fun z => z.2.1) h)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (congrArg (fun z => z.2.2) h)
  intro h
  exact Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mpr (h 0))
    (Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (h 1))
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (h 2)))

theorem mod_site {x y : Site} :
    project N T x = project N T y ↔ ∀ i, (length N T i:ℤ) ∣ x i-y i := by
  rw [← sub_eq_zero,← project_sub,mod_zero]
  rfl

theorem step_congr {x y : Site} (he : project N T x = project N T y) (i : Fin 3) :
    project N T (step x i) = project N T (step y i) := by rw [project_step,project_step,he]

end Grid
namespace Plane
variable {N T : ℕ} (P : Plane)

theorem box_congr {x y : Site} (h : project N T x = project N T y) (b : ℤ) :
    project N T (P.box b x) = project N T (P.box b y) := by
  apply mod_site.mpr
  intro i
  rw [box_apply,box_apply]
  split
  · rw [show 2*P.atCoord-x i-b-(2*P.atCoord-y i-b) = -(x i-y i) by ring]
    exact dvd_neg.mpr (mod_site.mp h i)
  exact mod_site.mp h i

theorem point_congr {x y : Site} (h : project N T x = project N T y) :
    project N T (P.point x) = project N T (P.point y) := by
  have he (w : Site) : P.point w = P.box 0 w := by
    funext i
    rw [point_apply,box_apply,sub_zero]
  rw [he x,he y]
  exact P.box_congr h 0

theorem reflect_apply (U : Links) (x : Site) (i : Fin 3) :
    P.reflect U (x,i) =
      if i = P.dir then (U (P.point (step x i),i))⁻¹ else U (P.point x,i) := by
  simp only [reflect,act,reverse,translate,shift_apply,signs,decide_eq_true_eq,point]

theorem repeats {U : Links} (hu : Repeats N T U) : Repeats N T (P.reflect U) := by
  intro x y he i
  rw [reflect_apply,reflect_apply,hu _ _ (P.point_congr he) i,
    hu _ _ (P.point_congr (step_congr he i)) i]

def send (b : ℤ) (x : Point N T) := project N T (P.box b (site x))

variable [NeZero N] [NeZero T]

theorem send_project (b : ℤ) (x : Site) :
    P.send b (project N T x) = project N T (P.box b x) :=
  P.box_congr (project_site _) b

theorem send_twice (b : ℤ) (x : Point N T) : P.send b (P.send b x) = x := by
  change P.send b (project N T (P.box b (site x))) = _
  rw [send_project,box_involution,project_site]

def perm (N T : ℕ) [NeZero N] [NeZero T] (b : ℤ) : Equiv.Perm (Point N T) :=
  ⟨P.send b,P.send b,P.send_twice b,P.send_twice b⟩

def onGrid (U : SpaceTime N T) := Grid.sample N T (P.reflect (lift U))

theorem lift_reflection (U : SpaceTime N T) : lift (P.onGrid U) = P.reflect (lift U) :=
  lift_sample (P.repeats (Grid.repeats U))

theorem grid_involution (U : SpaceTime N T) : P.onGrid (P.onGrid U) = U := by
  apply lift_injective
  rw [lift_reflection,lift_reflection,involution]

set_option synthInstance.maxSize 512 in
theorem measurable_onGrid : Measurable (P.onGrid (N := N) (T := T)) :=
  (continuous_sample N T).measurable.comp (P.measurable_reflect.comp continuous_lift.measurable)

theorem endpoint_reflection {n i : ℕ} (hi : i ≤ n) (U : Trial.States N T n) :
    endpoint N T n i ((P.scale (2^(n-i))).onGrid U) = P.onGrid (endpoint N T n i U) := by
  apply lift_injective
  rw [lift_endpoint hi,lift_reflection,commutes,lift_reflection,lift_endpoint hi]

end Plane
end KS
