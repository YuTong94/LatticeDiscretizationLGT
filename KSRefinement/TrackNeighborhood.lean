import KSRefinement.TrackPlane

/-!
# Finite propagation of the velocity iteration

Each update reads two adjacent spatial squares. A buffer of two
lattice spacings suffices even when the link belongs to a square
based at a different vertex.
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

section
omit [NeZero N] [NeZero M]

def Same {E : Type} (x : Vertex N) (y : Vertex M) (R : ℝ)
    (f : Link N → E) (g : Link M → E) :=
  ∀ (a : Plane), ‖a‖ ≤ R → ∀ i, f (advance x a,i) = g (advance y a,i)

structure Match (x : Vertex N) (y : Vertex M) (R : ℝ) (p : Data N) (q : Data M) : Prop where
  initial : Same x y R p.1 q.1
  final : Same x y R p.2.1 q.2.1
  time : p.2.2 = q.2.2

namespace Same
variable {E : Type} {f : Link N → E} {g : Link M → E}

theorem center (h : Same x y R f g) (hr : 0 ≤ R) (i : Fin 2) :
    f (x,i) = g (y,i) := by
  simpa only [advance_zero] using h 0 (by rwa [norm_zero]) i

theorem shrink (h : Same x y R f g) (hr : r ≤ R) : Same x y r f g :=
  fun a ha => h a (ha.trans hr)

theorem around (h : Same x y R f g) (ha : ‖a‖ + r ≤ R) :
    Same (advance x a) (advance y a) r f g := by
  intro b hb i
  rw [← advance_add,← advance_add]
  exact h _ ((norm_add_le ..).trans ((add_le_add le_rfl hb).trans ha)) i

theorem up (h : Same x y R f g) (hr : 1+r ≤ R) (i : Fin 2) :
    Same (x+axis i) (y+axis i) r f g := by
  rw [← advance_along,← advance_along]
  exact h.around (by rwa [along_norm])

theorem down (h : Same x y R f g) (hr : 1+r ≤ R) (i : Fin 2) :
    Same (x-axis i) (y-axis i) r f g := by
  rw [← advance_back,← advance_back]
  exact h.around (by rwa [norm_neg,along_norm])

end Same

theorem Match.shrink (h : Match x y R p q) (hr : r ≤ R) : Match x y r p q :=
  ⟨h.initial.shrink hr,h.final.shrink hr,h.time⟩

theorem Match.around (h : Match x y R p q) (ha : ‖a‖ + r ≤ R) :
    Match (advance x a) (advance y a) r p q :=
  ⟨h.initial.around ha,h.final.around ha,h.time⟩

theorem Match.refl (x : Vertex N) (R : ℝ) (p : Data N) : Match x x R p p :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩

theorem Match.flip (h : Match x y R p q) : Match y x R q p :=
  ⟨fun a ha i => (h.initial a ha i).symm,fun a ha i => (h.final a ha i).symm,h.time.symm⟩

variable {P : Motion N} {Q : Motion M}

theorem Same.position_eq (h : Same x y R P Q) (hm : Match x y R p q) :
    Same x y R (position p.1 P) (position q.1 Q) := by
  intro a ha i
  simp only [position,Pi.add_apply,fix_eq,int_eq,hm.initial a ha i,h a ha i]

theorem Same.staple_eq (h : Same x y 2 P Q) (i : Fin 2) :
    staple P (x,i) = staple Q (y,i) := by
  have hc := h.center (by norm_num)
  have hu (k : Fin 2) := (h.up (r := 0) (by norm_num) k).center le_rfl
  have hd := h.down (r := 1) (by norm_num) i.rev
  have hu' := (hd.up (r := 0) (by norm_num) i).center le_rfl
  simp only [staple,Pi.add_apply,Pi.mul_apply,Pi.star_apply,comp_apply,up₁,up₂,up₃,
    low₁,low₂,low₃,across,hc,hu,hd.center zero_le_one,hu']

theorem Same.accel_eq (h : Same x y 2 P Q) (hm : Match x y 2 p q) (i : Fin 2) :
    rhs p.1 p.2.2 P (x,i) = rhs q.1 q.2.2 Q (y,i) := by
  have hz := h.position_eq hm
  simp only [rhs,acceleration,force,projection,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,
    Pi.star_apply,hm.time,h.center (by norm_num),hz.center (by norm_num),hz.staple_eq]

theorem Same.step_eq (h : Same x y 2 P Q) (hm : Match x y 2 p q) (i : Fin 2) :
    step p.1 p.2.1 p.2.2 P (x,i) = step q.1 q.2.1 q.2.2 Q (y,i) := by
  simp only [step,Pi.add_apply,fix_eq,green_eq,Pi.sub_apply,hm.initial.center (by norm_num),
    hm.final.center (by norm_num),h.accel_eq hm]

end

def iterate (n : ℕ) (p : Data N) := (step p.1 p.2.1 p.2.2)^[n] 0

omit [NeZero N] [NeZero M] in
theorem Match.iterates (h : Match x y R p q) (n : ℕ) (hr : 2*n + r ≤ R) :
    Same x y r (iterate n p) (iterate n q) := by
  induction n generalizing r with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    have hi := ih (r := r+2) (by push_cast at hr; linarith)
    intro a ha i
    simp only [iterate,iterate_succ_apply']
    exact (hi.around (a := a) (r := 2) (by linarith)).step_eq
      (h.around (by push_cast at hr; linarith)) i

end KS.Microscopic.Path
