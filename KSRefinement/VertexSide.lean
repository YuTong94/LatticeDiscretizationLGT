import KSRefinement.HalfLaw

/-!
# Half-period geometry for unit edges on vertex cuts

The half-open color is appropriate for normal links. For tangential
links add the opposite fixed vertex plane to that color.
-/

noncomputable section
namespace KS.Torus
open Grid Cover

variable {N T : ℕ} [NeZero N] [NeZero T] (P : Plane)

def closedSide (P : Plane) (x : Point N T) := side P x = true ∨ P.send 0 x = x

omit [NeZero N] [NeZero T] in
theorem next_image (x : Point N T) : next (P.send 1 x) P.dir = P.send 0 x := by
  rw [Plane.send,Plane.send,next_project]
  congr 1
  funext i
  by_cases hi : i = P.dir
  · subst i
    rw [step_dir,Plane.box_apply,Plane.box_apply,ite_eq_left rfl,ite_eq_left rfl]
    ring
  rw [step_other _ hi,Plane.box_apply,Plane.box_apply,ite_eq_right hi,ite_eq_right hi]

theorem image_next (x : Point N T) : P.send 0 (next x P.dir) = P.send 1 x := by
  have ht := next_image P (P.send 1 x)
  rw [P.send_twice] at ht
  rw [ht,P.send_twice]

theorem next_color (h : EvenSizes N T) (x : Point N T) {i : Fin 3} (hi : i ≠ P.dir) :
    side P (next x i) = side P x := by
  rw [next_site,side_project _ h,step_other _ (Ne.symm hi)]
  rfl

theorem closed_next (h : EvenSizes N T) (x : Point N T) (hi : side P x = true)
    (i : Fin 3) : closedSide P (next x i) := by
  by_cases hc : side P (next x i) = true
  · exact Or.inl hc
  have he : i = P.dir := by
    by_contra hn
    exact hc ((next_color P h x hn).trans hi)
  subst i
  exact Or.inr ((image_next P x).trans (across P h x P.dir (fun e => hc (e.symm.trans hi))).1)

theorem closed_cover (h : EvenSizes N T) (x : Point N T) :
    closedSide P x ∨ closedSide P (P.send 0 x) := by
  cases hx : side P x
  · right
    rw [← next_image]
    exact closed_next P h _ (by rw [side_flip _ h,hx]; rfl) _
  exact Or.inl (Or.inl hx)

theorem closed_fixed (h : EvenSizes N T) {x : Point N T}
    (hl : closedSide P x) (hr : closedSide P (P.send 0 x)) : P.send 0 x = x := by
  rcases hl with hl|hl
  · rcases hr with hr|hr
    · have he : side P (P.send 1 x) ≠ side P (next (P.send 1 x) P.dir) := by
        rw [next_image,hr,side_flip _ h,hl]
        decide
      have hh := (across P h _ _ he).1
      rw [P.send_twice,next_image] at hh
      exact hh.symm
    rw [P.send_twice] at hr
    exact hr.symm
  exact hl

theorem zone_value (h : EvenSizes N T) {x : Site} (hx : x ∈ P.zone N T) :
    (x P.dir-P.atCoord) % (2*row N T P.dir) ≤ row N T P.dir := by
  obtain ⟨q,hq,hb⟩ := hx
  have hp := h.positive P.dir
  rw [← h.twice] at hq hb
  have he := Int.emod_eq_of_lt hq (show x P.dir-P.atCoord - 2*row N T P.dir*q <
    2*row N T P.dir by omega)
  rw [sub_eq_add_neg,Int.add_neg_mul_emod_self_left] at he
  rw [he]
  omega

theorem zone_closed (h : EvenSizes N T) {x : Site} (hx : x ∈ P.zone N T) :
    closedSide P (project N T x) := by
  rcases (zone_value P h hx).lt_or_eq with hl|he
  · exact Or.inl (by rw [side_project _ h,EvenCut.half,decide_eq_true_eq]; exact hl)
  right
  rw [Plane.send_project]
  apply mod_site.mpr
  intro i
  rw [Plane.box_apply]
  by_cases hi : i = P.dir
  · subst i
    rw [ite_eq_left rfl,← h.twice]
    let a := x P.dir-P.atCoord
    have hm : a ≡ row N T P.dir [ZMOD 2*row N T P.dir] := by
      change a % _ = _ % _
      rw [show a % (2*row N T P.dir) = row N T P.dir from he,
        Int.emod_eq_of_lt (h.positive _).le (by have := h.positive P.dir; omega)]
    have hd := Int.modEq_iff_dvd.mp (hm.mul_left 2)
    rw [show 2*P.atCoord - x P.dir - 0 - x P.dir = 2*row N T P.dir-2*a-2*row N T P.dir by
      unfold a; ring]
    exact dvd_sub hd (dvd_refl _)
  simp [hi]

theorem zone_normal (h : EvenSizes N T) (hs : 4 ≤ Grid.length N T P.dir)
    {x : Site} (hx : x ∈ P.zone N T) (hy : step x P.dir ∈ P.zone N T) :
    side P (project N T x) = true := by
  rw [side_project _ h,EvenCut.half,decide_eq_true_eq]
  rcases (zone_value P h hx).lt_or_eq with hl|he
  · exact hl
  have hp : 2 ≤ row N T P.dir := by have := h.twice P.dir; omega
  have hb := zone_value P h hy
  rw [step_dir,show x P.dir+1-P.atCoord = x P.dir-P.atCoord+1 by ring,
    ← Int.emod_add_emod (x P.dir-P.atCoord) _ 1,he,Int.emod_eq_of_lt (by omega) (by omega)] at hb
  omega

end KS.Torus
