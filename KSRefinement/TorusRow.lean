import KSRefinement.EvenCut

/-!
# The two colors of a cut of an even periodic tile lattice

Tiles are indexed by their lower corners in units of the tile side.
The lattice of tile indices can have different spatial and temporal
periods. No common power of two is required beyond evenness.
-/

noncomputable section
namespace KS.Torus
open Grid Cover

structure EvenSizes (N T : ℕ) : Prop where
  space : 2 ∣ N
  time : 2 ∣ T

def row (N T : ℕ) (d : Fin 3) : ℤ := (Grid.length N T d / 2 : ℕ)

variable {N T : ℕ} (P : Plane)

theorem EvenSizes.twice (h : EvenSizes N T) (d : Fin 3) :
    2 * row N T d = (Grid.length N T d:ℤ) := by
  have hh : 2 ∣ Grid.length N T d := by unfold Grid.length; split; exact h.time; exact h.space
  unfold row
  exact_mod_cast Nat.mul_div_cancel' hh

theorem EvenSizes.positive [NeZero N] [NeZero T] (h : EvenSizes N T) (d : Fin 3) :
    0 < row N T d := by
  have := Grid.length_pos N T d
  have := h.twice d
  omega

def side (P : Plane) (x : Point N T) :=
  EvenCut.half (row N T P.dir) (site x P.dir - P.atCoord)

def next (x : Point N T) (d : Fin 3) : Point N T := x + direction N T d

theorem next_project (x : Site) (d : Fin 3) :
    next (project N T x) d = project N T (step x d) := (project_step _ _ _ _).symm

variable [NeZero N] [NeZero T]

theorem next_site (x : Point N T) (d : Fin 3) :
    next x d = project N T (step (site x) d) := by rw [project_step,project_site,next]

theorem side_project (h : EvenSizes N T) (x : Site) :
    side P (project N T x) = EvenCut.half (row N T P.dir) (x P.dir-P.atCoord) := by
  apply EvenCut.congr
  rw [sub_sub_sub_cancel_right,h.twice]
  exact mod_site.mp (project_site (project N T x)) P.dir

theorem side_flip (h : EvenSizes N T) (x : Point N T) :
    side P (P.send 1 x) = !side P x := by
  rw [Plane.send,side_project _ h,Plane.box_apply,ite_eq_left rfl,side,
    show 2*P.atCoord-site x P.dir-1-P.atCoord = -1-(site x P.dir-P.atCoord) by ring]
  exact EvenCut.reflect (h.positive _) _

theorem step_dir (x : Site) (d : Fin 3) : step x d d = x d + 1 := by simp [step]

theorem step_other (x : Site) {i j : Fin 3} (h : j ≠ i) : step x i j = x j := by
  simp [step,h]

theorem across (h : EvenSizes N T) (x : Point N T) (d : Fin 3)
    (ha : side P x ≠ side P (next x d)) :
    P.send 1 x = next x d ∧ P.send 1 (next x d) = x := by
  have hh := ha
  rw [next_site,side_project _ h,side] at hh
  have he : d = P.dir := by
    by_contra hn
    rw [step_other _ (Ne.symm hn)] at hh
    exact hh rfl
  subst d
  rw [step_dir,show site x P.dir+1-P.atCoord = site x P.dir-P.atCoord+1 by ring] at hh
  have hc := EvenCut.crosses (h.positive _) _ hh
  rw [h.twice] at hc
  have hm : P.send 1 x = next x P.dir := by
    rw [Plane.send,next_site]
    apply mod_site.mpr
    intro i
    rw [Plane.box_apply]
    by_cases hi : i = P.dir
    · subst i
      rw [ite_eq_left rfl,step_dir,show 2*P.atCoord-site x P.dir-1-(site x P.dir+1) =
        -(2*(site x P.dir-P.atCoord+1)) by ring]
      exact dvd_neg.mpr hc
    rw [ite_eq_right hi,step_other _ hi,sub_self]
    exact dvd_zero _
  exact ⟨hm,by rw [← hm,P.send_twice]⟩

def cutAt (x : Point N T) (d : Fin 3) : Plane := ⟨d,site x d+1⟩

theorem split_at (h : EvenSizes N T) (x : Point N T) (d : Fin 3) :
    side (cutAt x d) x ≠ side (cutAt x d) (next x d) := by
  rw [next_site,side_project _ h,side]
  simp only [cutAt,step_dir,sub_self,show site x d-(site x d+1) = -1 by ring]
  exact EvenCut.adjacent (h.positive _)

end KS.Torus
