import KSRefinement.SpatialSlope

/-!
# Bilinear estimates for shifted first differences
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Wilson Finset
variable {f g : Data N} {a : Vertex N} {L C : ℝ}
variable {I : Type} [Fintype I] {Q : Stencil N I} {e : Term N}

def Term.cross (e : Term N) (f g : Data N) :=
  move e.first (f e.left) * move e.last (D e.dir g e.right)

theorem Term.diagonal (e : Term N) (f : Data N) : e.cross f f = e.eval f := by
  funext x
  simp only [cross,eval,Pi.mul_apply,move_apply,D_apply,diff_apply,add_right_comm x e.dir e.last]

theorem Term.cross_bound (e : Term N) (f : Data N) (hg : Slope g B) :
    ‖e.cross f g‖ ≤ ‖f‖ * B := by
  have := hg.nonneg
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  rw [cross,Pi.mul_apply,norm_mul,move_apply,move_apply]
  exact mul_le_mul (at_le ..) ((at_le ..).trans (hg e.dir e.valid)) (norm_nonneg _) (norm_nonneg _)

theorem Term.difference (e : Term N) (f g : Data N) :
    e.eval f - e.eval g = e.cross f (f-g) + e.cross (f-g) g := by
  rw [← e.diagonal,← e.diagonal]
  simp only [cross,map_sub,Pi.sub_apply,mul_sub,sub_mul]
  abel

theorem Term.diff_bound (e : Term N) (hg : Slope g B) (hd : Slope (f-g) E) :
    ‖e.eval f - e.eval g‖ ≤ ‖f‖ * E + ‖f-g‖ * B := by
  rw [e.difference]
  exact (norm_add_le ..).trans (add_le_add (e.cross_bound _ hd) (e.cross_bound _ hg))

theorem Stencil.quadratic (hQ : Q.Bounded C) (hf : Slope f B) :
    ‖Q.eval f‖ ≤ C * (‖f‖ * B) := by
  rw [← P_zero (Q.eval f)]
  apply Q.spatial_bound hQ _ (mul_nonneg (norm_nonneg _) hf.nonneg)
  intro i
  rw [heat_zero,ContinuousLinearMap.one_apply,← Term.diagonal]
  exact Term.cross_bound _ _ hf

theorem Stencil.difference (hQ : Q.Bounded C) (hg : Slope g B) (hd : Slope (f-g) E) :
    ‖Q.eval f - Q.eval g‖ ≤ C * (‖f‖ * E + ‖f-g‖ * B) := by
  have hc : 0 ≤ C := (sum_nonneg fun _ _ => abs_nonneg _).trans (hQ (0,0))
  have := hg.nonneg
  have := hd.nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro o
  rw [Pi.sub_apply,eval,eval,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (hQ o) (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Q.term i).diff_bound hg hd) (abs_nonneg _)

end KS.SpatialFlow
