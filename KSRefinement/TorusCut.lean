import KSRefinement.TorusRow

/-!
# The tile graph and its cuts in all three directions

The disagreement graph uses one outgoing edge per direction at
every tile. Parallel edges in a two-tile periodic direction remain
distinct. The label type can be any enumeration of the torus.
-/

noncomputable section
namespace KS.Torus
open Grid Cover Reflection

theorem constant_line (f : ℤ → Bool) (h : ∀ i, f i = f (i+1)) (x : ℤ) : f x = f 0 := by
  refine Int.inductionOn' x 0 rfl ?_ ?_
  · intro i _ ih
    exact (h i).symm.trans ih
  · intro i _ ih
    exact (h (i-1)).trans (by rwa [sub_add_cancel])

theorem constant_grid (f : Site → Bool) (h : ∀ x i, f x = f (step x i)) (x : Site) :
    f x = f 0 := by
  have a := constant_line (fun t => f (point t 0 0))
    (fun t => by simpa only [step0] using h (point t 0 0) 0) (x 0)
  have b := constant_line (fun t => f (point (x 0) t 0))
    (fun t => by simpa only [step1] using h (point (x 0) t 0) 1) (x 1)
  have c := constant_line (fun t => f (point (x 0) (x 1) t))
    (fun t => by simpa only [step2] using h (point (x 0) (x 1) t) 2) (x 2)
  rw [← point_eta x]
  exact c.trans (b.trans (a.trans (congrArg f (point_eta 0))))

variable {N T : ℕ} [NeZero N] [NeZero T] {I : Type} (e : I ≃ Point N T)

def faces : Faces I where
  E := Point N T × Fin 3
  s x := e.symm x.1
  t x := e.symm (next x.1 x.2)
  detects := by
    intro v hv
    by_contra! h
    apply hv
    let f := fun x => v (e.symm (project N T x))
    have hh (x : Site) (i : Fin 3) : f x = f (step x i) := by
      simpa only [next_project] using h (project N T x,i)
    refine ⟨f 0,funext fun b => ?_⟩
    simpa only [f,project_site,Equiv.symm_apply_apply] using constant_grid f hh (site (e b))

variable (P : Plane)

theorem next_same (x : Point N T) {i : Fin 3} (hi : i = P.dir) :
    next (P.send 1 (next x i)) i = P.send 1 x := by
  subst i
  rw [next_site x,P.send_project,next_project,Plane.send]
  congr 1
  funext j
  by_cases h : j = P.dir
  · subst j
    rw [step_dir,Plane.box_apply,Plane.box_apply,step_dir,ite_eq_left rfl,ite_eq_left rfl]
    ring
  rw [step_other _ h,Plane.box_apply,Plane.box_apply,ite_eq_right h,ite_eq_right h,step_other _ h]

theorem next_diff (x : Point N T) {i : Fin 3} (hi : i ≠ P.dir) :
    next (P.send 1 x) i = P.send 1 (next x i) := by
  rw [next_site x,P.send_project,Plane.send,next_project]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    rw [step_dir,Plane.box_apply,Plane.box_apply,step_dir,ite_eq_right hi,ite_eq_right hi]
  rw [step_other _ h,Plane.box_apply,Plane.box_apply,step_other _ h]

def mirrorEdge (a : Point N T × Fin 3) : Point N T × Fin 3 :=
  (if a.2 = P.dir then P.send 1 (next a.1 a.2) else P.send 1 a.1,a.2)

theorem invol_edge (a : Point N T × Fin 3) : mirrorEdge P (mirrorEdge P a) = a := by
  rcases a with ⟨x,i⟩
  by_cases hi : i = P.dir
  · simp only [mirrorEdge,ite_eq_left hi,next_same P x hi,P.send_twice]
  simp only [mirrorEdge,ite_eq_right hi,P.send_twice]

def edgePerm (N T : ℕ) [NeZero N] [NeZero T] : Equiv.Perm (Point N T × Fin 3) :=
  ⟨mirrorEdge P,mirrorEdge P,invol_edge P,invol_edge P⟩

def cut (h : EvenSizes N T) : (faces e).Cut where
  side j := side P (e j)
  mirror := (e.trans (P.perm N T 1)).trans e.symm
  invol j := by simp [Plane.perm,P.send_twice]
  flip j := by simp [Plane.perm,side_flip P h]
  perm := edgePerm P _ _
  maps := by
    rintro ⟨x,i⟩
    have he (k : Fin 3) : edgePerm P N T (x,k) = mirrorEdge P (x,k) := rfl
    by_cases hi : i = P.dir
    · right
      simp [faces,Plane.perm,hi]
      erw [he]
      simp [mirrorEdge,next_same P x rfl]
    left
    simp [faces,Plane.perm]
    erw [he]
    simp [mirrorEdge,hi,next_diff P x hi]
  crosses := by
    rintro ⟨x,i⟩ ha
    simp only [faces,Equiv.apply_symm_apply] at ha
    obtain ⟨hl,hr⟩ := across P h x i ha
    simp [faces,Plane.perm,hl,hr]

theorem board {F : (I → Bool) → ℝ} (h : EvenSizes N T)
    (hk : ∀ Q : Plane, Nonempty ((cut e Q h).Kernel F)) : Board F := by
  refine ⟨faces e,?_⟩
  rintro ⟨x,i⟩
  refine ⟨cut e (cutAt x i) h,?_,hk _⟩
  simp only [cut,faces,Equiv.apply_symm_apply]
  exact split_at h x i

end KS.Torus
