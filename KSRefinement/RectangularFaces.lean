import KSRefinement.TorusCut

/-!
# Periodic faces with three independent even tile counts

A rectangular tile need not have equal sides in the two spatial
directions. This version of the periodic cut construction allows all
three numbers of tiles to vary independently. It uses the same
one-dimensional reflections as the cubic layout of the physical proof.
-/

noncomputable section
namespace KS.Reflection
open Cover Torus

structure Shape where
  half : Fin 3 → ℕ
  pos : ∀ i, 0 < half i

namespace Shape
variable (s : Shape)

def width (i : Fin 3) := 2 * s.half i

instance (i : Fin 3) : NeZero (s.width i) := ⟨(mul_pos (by decide) (s.pos i)).ne'⟩

abbrev Cells := (i : Fin 3) → ZMod (s.width i)

def project (x : Site) : s.Cells := fun i => x i

def site (x : s.Cells) : Site := fun i => (x i).val

theorem project_site (x : s.Cells) : s.project (s.site x) = x := by
  funext i
  simp [project,site]

theorem mod_site {x y : Site} :
    s.project x = s.project y ↔ ∀ i, (s.width i:ℤ) ∣ x i - y i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  rfl

def move (x : s.Cells) (d : Fin 3) := s.project (step (s.site x) d)

theorem move_project (x : Site) (d : Fin 3) :
    s.move (s.project x) d = s.project (step x d) := by
  apply s.mod_site.mpr
  intro i
  simpa only [step,Pi.add_apply,add_sub_add_right_eq_sub] using
    s.mod_site.mp (s.project_site (s.project x)) i

def faces : Faces s.Cells where
  E := s.Cells × Fin 3
  s x := x.1
  t x := s.move x.1 x.2
  detects := by
    intro v hv
    by_contra! h
    apply hv
    let f := fun x => v (s.project x)
    have hh (x : Site) (i : Fin 3) : f x = f (step x i) := by
      simpa only [s.move_project] using h (s.project x,i)
    refine ⟨f 0,funext fun b => ?_⟩
    simpa only [f,s.project_site] using constant_grid f hh (s.site b)

variable (P : Plane)
def send (x : s.Cells) := s.project (P.box 1 (s.site x))

theorem send_project (x : Site) :
    s.send P (s.project x) = s.project (P.box 1 x) := by
  apply s.mod_site.mpr
  intro i
  rw [Plane.box_apply,Plane.box_apply]
  have h := s.mod_site.mp (s.project_site (s.project x)) i
  split
  · rw [show 2*P.atCoord-s.site (s.project x) i-1-(2*P.atCoord-x i-1) =
      -(s.site (s.project x) i-x i) by ring]
    exact dvd_neg.mpr h
  exact h

theorem twice (x : s.Cells) : s.send P (s.send P x) = x := by
  change s.send P (s.project (P.box 1 (s.site x))) = _
  rw [s.send_project,Plane.box_involution,s.project_site]

def side (x : s.Cells) := EvenCut.half (s.half P.dir) (s.site x P.dir-P.atCoord)

theorem side_project (x : Site) :
    s.side P (s.project x) = EvenCut.half (s.half P.dir) (x P.dir-P.atCoord) := by
  apply EvenCut.congr
  rw [sub_sub_sub_cancel_right]
  simpa only [width,Nat.cast_mul,Nat.cast_ofNat] using
    s.mod_site.mp (s.project_site (s.project x)) P.dir

theorem flip (x : s.Cells) : s.side P (s.send P x) = !s.side P x := by
  rw [send,s.side_project,Plane.box_apply,ite_eq_left rfl,side,
    show 2*P.atCoord-s.site x P.dir-1-P.atCoord = -1-(s.site x P.dir-P.atCoord) by ring]
  exact EvenCut.reflect (Int.natCast_pos.mpr (s.pos _)) _

theorem crosses (x : s.Cells) (d : Fin 3) (ha : s.side P x ≠ s.side P (s.move x d)) :
    s.send P x = s.move x d ∧ s.send P (s.move x d) = x := by
  rw [move,s.side_project,side] at ha
  have he : d = P.dir := by
    by_contra hn
    rw [step_other _ (Ne.symm hn)] at ha
    exact ha rfl
  subst d
  rw [step_dir,show s.site x P.dir+1-P.atCoord = s.site x P.dir-P.atCoord+1 by ring] at ha
  have hc := EvenCut.crosses (Int.natCast_pos.mpr (s.pos _)) _ ha
  have hm : s.send P x = s.move x P.dir := by
    apply s.mod_site.mpr
    intro i
    rw [Plane.box_apply]
    by_cases hi : i = P.dir
    · subst i
      rw [ite_eq_left rfl,step_dir,show 2*P.atCoord-s.site x P.dir-1-(s.site x P.dir+1) =
        -(2*(s.site x P.dir-P.atCoord+1)) by ring]
      simpa only [width,Nat.cast_mul,Nat.cast_ofNat] using dvd_neg.mpr hc
    rw [ite_eq_right hi,step_other _ hi,sub_self]
    exact dvd_zero _
  exact ⟨hm,by rw [← hm,s.twice]⟩

def plane (x : s.Cells) (d : Fin 3) : Plane := ⟨d,s.site x d+1⟩

theorem split_at (x : s.Cells) (d : Fin 3) :
    s.side (s.plane x d) x ≠ s.side (s.plane x d) (s.move x d) := by
  rw [move,s.side_project,side]
  simp only [plane,step_dir,sub_self,show s.site x d-(s.site x d+1) = -1 by ring]
  exact EvenCut.adjacent (Int.natCast_pos.mpr (s.pos _))

end Shape
end KS.Reflection
