import KSRefinement.WilsonPatchShift

/-!
# Consistency of the exact quadratic stencil on aligned grids
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Finset Smooth Set
variable {M m : ℕ} [NeZero M] {f : Data N} {a : Vertex N} {b : Vertex M} {A B E K t τ : ℝ}

structure Matches (m : ℕ) (e : Term N) (d : Term M) : Prop where
  left : d.left = e.left
  right : d.right = e.right
  direction : aligned N m d.dir = m • e.dir
  first : Nearby e.first
  first' : Nearby d.first
  last : Nearby e.last
  last' : Nearby d.last

omit [NeZero N] in
theorem next_aligned (hn : N = M*m) (s : Slot) (c : Bool) :
    aligned N m (next M s c) = m • next N s c := by
  unfold next
  split
  · exact aligned_axis hn _
  rw [aligned_neg hn,aligned_axis hn,smul_neg]

omit [NeZero N] in
theorem term_matches (hn : N = M*m) (j : Index) : Matches m (term N j) (term M j) := by
  unfold term
  split
  · exact ⟨rfl,rfl,next_aligned hn _ _,nearby_offset ..,nearby_offset ..,
      nearby_base ..,nearby_base ..⟩
  exact ⟨rfl,rfl,next_aligned hn _ _,nearby_zero _,nearby_zero _,nearby_base ..,nearby_base ..⟩

theorem term_eval (e : Term N) (x : Vertex N) (f : Data N) :
    e.eval f x = f e.left (x+e.first) * D e.dir f e.right (x+e.last) := by
  rw [← Term.diagonal,Term.cross,Pi.mul_apply,move_apply,move_apply]

theorem Matches.compare {e : Term N} {d : Term M} (hd : Matches m e d)
    (hn : N = M*m) (hg : Slope f B) (he : Second f E) (x : Vertex M) :
    ‖d.eval (sample M N m f) x - e.eval f (aligned N m x)‖ ≤
      5 * mesh M * (‖f‖ * E + B^2) := by
  have hp := hg.nonneg
  have hm := mesh_pos M
  rw [term_eval,term_eval,hd.left,hd.right]
  have h₁ := hd.first.sample_shift hn hd.first' hg e.left x
  have h₂ := hd.last.sample_diff hn hd.last' e.valid hd.direction he e.right x
  have hv := (at_le (sample M N m f) e.left (x+d.first)).trans (sample_bound M m f)
  have hw := (at_le (D e.dir f) e.right (aligned N m x+e.last)).trans (hg _ e.valid)
  rw [show ∀ a b c d : ℝ, a*b - c*d = a*(b-d) + (a-c)*d by intros; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul hv h₂ (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul h₁ hw (norm_nonneg _) (by positivity))).trans ?_
  linarith only [show 0 ≤ mesh M * B^2 by positivity]

theorem stencil_compare (hn : N = M*m) (hg : Slope f B) (he : Second f E) :
    ‖(stencil M).eval (sample M N m f) - sample M N m ((stencil N).eval f)‖ ≤
      mass * (5 * mesh M * (‖f‖ * E + B^2)) := by
  have hE := (he _ (step_axis 0)).nonneg
  have hm := mesh_pos M
  have h₀ : 0 ≤ 5 * mesh M * (‖f‖ * E + B^2) := by positivity
  apply data_le (mul_nonneg mass_nonneg h₀)
  intro o x
  rw [Pi.sub_apply,Pi.sub_apply,sample_apply_raw,Stencil.eval,Stencil.eval,
    Finset.sum_apply,Finset.sum_apply,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (stencil_bounded M o) h₀))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  simp only [stencil,Pi.smul_apply,smul_eq_mul,← mul_sub,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((term_matches hn j).compare hn hg he x) (abs_nonneg _)

end KS.SpatialFlow.Local
