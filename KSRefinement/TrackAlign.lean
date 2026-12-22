import KSRefinement.TrackZone

/-!
# Aligning finite spatial neighborhoods

Shortest representatives give inverse identifications on the matching
balls. In particular the construction also works when both periods
coincide and the ball wraps around the torus.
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

def align (x : Vertex N) (y : Vertex M) (z : Vertex N) : Vertex M :=
  advance y (displacement x z)

omit [NeZero N] in
theorem align_le (x : Vertex N) (y : Vertex M) (z : Vertex N) :
    span y (align x y z) ≤ span x z := span_advance _ _

theorem Fits.advance (h : Fits N M R) (x : Vertex N) (y : Vertex M) (ha : ‖a‖ ≤ R) :
    align x y (advance x a) = advance y a := by
  rw [align,h.reps x y ha,recover]

theorem Fits.reverse (h : Fits N M R) (y : Vertex M) (hz : span x z ≤ R) :
    align y x (align x y z) = z := by
  change align y x (Path.advance y (displacement x z)) = z
  rw [h.symm.advance y x hz,recover]

theorem Fits.span_eq (h : Fits N M R) (y : Vertex M) (hz : span x z ≤ R) :
    span y (align x y z) = span x z := by
  refine le_antisymm (align_le ..) ?_
  have he := align_le y x (align x y z)
  rwa [h.reverse y hz] at he

def replaceNear (x : Vertex N) (y : Vertex M) (R : ℝ) (P : Frame N) (Q : Frame M) : Frame N :=
  fun l => if span x l.1 ≤ R then Q (align x y l.1,l.2) else P l

theorem Fits.replace_eq (h : Fits N M R) (x : Vertex N) (y : Vertex M)
    (P : Frame N) (Q : Frame M) :
    Same x y R (replaceNear x y R P Q) Q := by
  intro a ha i
  simp only [replaceNear,ite_eq_left ((span_advance x a).trans ha),h.advance x y ha]

omit [NeZero M] in
theorem NearField.replace_bound {P : Frame N} {Q : Frame M} (h : NearField x y R D P Q)
    (hd : 0 ≤ D) : ‖replaceNear x y R P Q - P‖ ≤ D := by
  refine (pi_norm_le_iff_of_nonneg hd).mpr fun l => ?_
  rw [Pi.sub_apply,replaceNear]
  split
  · rename_i hl
    have he := h (displacement x l.1) hl l.2
    rw [recover,Prod.mk.eta,norm_sub_rev] at he
    exact he
  rwa [sub_self,norm_zero]

def patch (x : Vertex N) (y : Vertex M) (R : ℝ) (p : Data N) (q : Data M) : Data N :=
  (replaceNear x y R p.1 q.1, replaceNear x y R p.2.1 q.2.1,p.2.2)

theorem NearData.match_patch (h : NearData x y R D p q) (hf : Fits N M R) :
    Match x y R (patch x y R p q) q :=
  ⟨hf.replace_eq _ _ _ _,hf.replace_eq _ _ _ _,h.time⟩

omit [NeZero M] in
theorem NearData.patch_le (h : NearData x y R D p q) (hd : 0 ≤ D) :
    ‖patch x y R p q - p‖ ≤ D :=
  norm_prod_le_iff.mpr ⟨h.initial.replace_bound hd,
    norm_prod_le_iff.mpr ⟨h.final.replace_bound hd,by simp [patch,hd]⟩⟩

theorem NearData.adjust (h : NearData x y R D p q) (hf : Fits N M R) (hd : 0 ≤ D) :
    ∃ v : Data N, Match x y R v q ∧ ‖v-p‖ ≤ D :=
  ⟨_,h.match_patch hf,h.patch_le hd⟩

end KS.Microscopic.Path
