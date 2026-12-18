import KSRefinement.TrackLocalIntegral

/-!
# Response to varying a distant terminal link

Compare a direction supported on one link with the zero direction.
At positive distance the two variations coincide on the half-radius
neighborhood. Derivative interpolation on uniform inner regions
then recovers the same type of decay at every fixed order.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}
variable {v : Quat}

theorem missing_link (h : R < span x e.1) (v : Quat) :
    Match x x R (atLink e v) 0 := by
  rw [atLink_at]
  refine ⟨fun _ _ _ => rfl,?_,rfl⟩
  intro a ha i
  have hn : (advance x a,i) ≠ e := by
    intro he
    have hm : advance x a = e.1 := congrArg Prod.fst he
    exact (not_le_of_gt h) (by rw [← hm]; exact (span_advance x a).trans ha)
  change place e v _ = 0
  rw [place_at,ite_eq_right hn]

def Response (F : SiteFn) (N : ℕ) [NeZero N] (x : Vertex N) (e : Link N) (v : Quat) :=
  fixedDir (F N x) (atLink e v)

theorem Local.far (h : Local F) (hr : Room r) :
    ∃ η C, 0 < η ∧ 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : Data N), Zone r p →
      ∀ (x : Vertex N) (e : Link N) (v : Quat), ‖v‖ ≤ 1 →
        ‖Response F N x e v p‖ ≤ C * exp (-η * span x e.1) := by
  obtain ⟨η,C,hη,hc,hd⟩ := h.direction hr
  obtain ⟨A,_,hj⟩ := h.jets hr (0+1)
  refine ⟨η/2,max C A,half_pos hη,hc.trans (le_max_left ..),?_⟩
  intro N _ p hp x e v hv
  have ht := (atLink_le e v).trans hv
  rcases (span_nonneg x e.1).eq_or_lt with hz | hz
  · rw [← hz,mul_zero,exp_zero,mul_one]
    exact ((hj hp x).fixedDir_le ht).value.trans (le_max_right ..)
  have he := hd.exact hp hp (half_pos hz).le (Or.inl rfl) (Match.refl x _ p)
    (missing_link (half_lt_self hz) v) (ht.trans one_le_two) (by simp)
  rw [map_zero,sub_zero,show -η*(span x e.1/2) = -(η/2)*span x e.1 by ring] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le)

theorem shift_jet {H : Data N → ℝ} {w : Data N} (hp : Zone r p)
    (hw : ‖w‖ ≤ 1) (hj : AtBound n H (p+w) A) :
    AtBound n (fun z => H (p+z)) w (AtBound.compCost n A 3) :=
  hj.comp (f := fun z => p+z)
    (((AtBound.const hp.within.bound).add (AtBound.identity hw n)).mono (by norm_num))

theorem unshift_jet {H : Data N → ℝ} (hp : Zone r p)
    (hj : AtBound n (fun z => H (p+z)) 0 (A*B)) :
    AtBound n H p (AtBound.compCost n A 4 * B) := by
  have h₁ : AtBound n (fun z => z-p) p 4 :=
    ((AtBound.identity hp.within.bound n).sub (AtBound.const hp.within.bound)).mono (by norm_num)
  have h₂ : AtBound n (fun z => H (p+z)) (p-p) (A*B) := by rwa [sub_self]
  have he : AtBound.compCost n A 4 * B = AtBound.compCost n (A*B) 4 := by
    unfold AtBound.compCost; ring
  rw [he]
  refine (h₂.comp (f := fun z => z-p) h₁).congr (Eventually.of_forall fun z => ?_)
  simp only [comp_apply,add_sub_cancel]

theorem Local.far_jet (h : Local F) (hr : Room r) (n : ℕ) :
    ∃ η C, 0 < η ∧ 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : Data N), Zone r p →
      ∀ (x : Vertex N) (e : Link N) (v : Quat), ‖v‖ ≤ 1 →
        AtBound n (Response F N x e v) p (C * exp (-η * span x e.1)) := by
  obtain ⟨s,hrs,hs⟩ := hr.larger
  obtain ⟨η,A,hη,hA,hv⟩ := h.far hs
  obtain ⟨δ,hδ',hm⟩ := margin hr hs hrs
  let d := min δ 1
  have hd : 0 < d := lt_min hδ' zero_lt_one
  obtain ⟨m,_,hh⟩ := higher_rate n (half_pos hη) (half_lt_self hη)
  obtain ⟨K,_,hK⟩ := hh (half_lt_self hd)
  obtain ⟨B,_,hj⟩ := h.jets hs (m+1)
  let C := max A (AtBound.compCost m B 3)
  have hc : 0 ≤ C := (zero_le_one.trans hA).trans (le_max_left ..)
  refine ⟨η/2,max 1 (AtBound.compCost n (K*C) 4),half_pos hη,le_max_left ..,?_⟩
  intro N _ p hp x e v hv'
  have hh' (w : Data N) (hw : ‖w‖ < d) : Zone s (p+w) :=
    hm _ p _ hp (by rw [add_sub_cancel_left]; exact hw.trans_le (min_le_left ..))
  refine (unshift_jet (H := Response F N x e v) (n := n) (A := K*C)
    (B := exp (-(η/2)*span x e.1)) hp ?_).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)
  refine hK (Data N) hc (span_nonneg x e.1) (fun z => Response F N x e v (p+z))
    (fun w hw => ?_) (fun w hw => ?_) _ (by rw [norm_zero]; exact half_pos hd)
  · exact (shift_jet (H := Response F N x e v) hp (hw.le.trans (min_le_right ..))
      ((hj (hh' w hw) x).fixedDir_le ((atLink_le e v).trans hv'))).mono (le_max_right ..)
  exact (hv _ _ (hh' w hw) x e v hv').trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le)

end KS.Microscopic.Path
