import KSRefinement.LevelSmooth
import KSRefinement.Spectral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Positivity and smoothness of the two determinant factors in (6)

The Jacobian on the full coordinate space need not be symmetric.
The line from the identity to it stays invertible, so its determinant
has positive sign. The Gram determinant is positive by its gap.
-/
noncomputable section
namespace KS.Decay
open Set
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [PseudoMetricSpace Z]
  {p : X → Z} {M : Matrix X X ℝ} {η g : ℝ}

theorem ExpRows.det_pos (hh : ExpRows p p η (1/2) M) (hη : 0 ≤ η) :
    0 < (1 + M).det := by
  let A (t : ℝ) := (1 : Matrix X X ℝ) + t • M
  have hc : Continuous (fun t => (A t).det) :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  by_contra! h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Icc (A 1).det (A 0).det by simp [A,h])
  letI : PseudoMetricSpace X := PseudoMetricSpace.induced p inferInstance
  have hr : Rows η (1/2) (1-A t) := by
    intro i
    rw [show 1 - A t = -(t • M) by unfold A; abel]
    refine (Finset.sum_le_sum fun j _ => ?_).trans (hh i)
    rw [Matrix.neg_apply,abs_neg,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) ht.2) (Real.exp_pos _).le
  have hu := Matrix.mulVec_injective_iff_isUnit.mp
    (hr.nearIdentity_injective hη (by norm_num))
  exact ((A t).isUnit_iff_isUnit_det.mp hu).ne_zero he

theorem Gap.det_pos (h : Gap g M) (hg : 0 < g) (hs : ∀ i j, M i j = M j i) :
    0 < M.det := (h.posDef hg hs).det_pos

theorem det_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix X X ℝ} {z : E} {n : ℕ}
    (h : ∀ i j, ContDiffAt ℝ n (fun w => A w i j) z) :
    ContDiffAt ℝ n (fun w => (A w).det) z := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => h (σ i) i)

variable [Fintype Y] [DecidableEq Y] {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}
  {f : (X → ℝ) → Y → ℝ} {z : X → ℝ} {r : ℝ}

omit [DecidableEq X] in
theorem gram_det_pos (h : Gap g (L*Lᵀ)) (hg : 0 < g) : 0 < (L*Lᵀ).det := by
  apply h.det_pos hg
  intro i j
  rw [← Matrix.transpose_apply (L*Lᵀ) j i,Matrix.transpose_mul,Matrix.transpose_transpose]

def rectDet (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (f : (X → ℝ) → Y → ℝ)
    (z : X → ℝ) := (1 + liftMatrix L R f z).det

def gramWeight (L : Matrix Y X ℝ) := (Real.sqrt (L*Lᵀ).det)⁻¹

def levelWeight (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (f : (X → ℝ) → Y → ℝ)
    (z : X → ℝ) := gramWeight L * (rectDet L R f z)⁻¹

namespace LevelChart
variable (h : LevelChart p L R f r η)
include h

theorem rect_pos (hz : ‖z‖ ≤ r) : 0 < rectDet L R f z := (h.rows z hz).det_pos h.decay.le

theorem rect_smooth (hz : ‖z‖ ≤ r) (n : ℕ) : ContDiffAt ℝ n (rectDet L R f) z := by
  have hD := (h.smooth z hz (n+1)).fderiv_right (m := n) (by simp)
  apply det_smooth
  intro i j
  simp only [liftMatrix,Matrix.add_apply,Matrix.mul_apply,Matrix.sub_apply,Flat.jacobian]
  apply contDiffAt_const.add
  refine ContDiffAt.sum fun a _ => contDiffAt_const.mul (ContDiffAt.sub ?_ contDiffAt_const)
  exact contDiffAt_pi.mp (hD.clm_apply (contDiffAt_const (c := Flat.unit j))) a

theorem weight_pos (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (hz : ‖z‖ ≤ r) :
    0 < levelWeight L R f z :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.2 (gram_det_pos hG hg))) (inv_pos.mpr (h.rect_pos hz))

theorem weight_smooth (hz : ‖z‖ ≤ r) (n : ℕ) : ContDiffAt ℝ n (levelWeight L R f) z :=
  contDiffAt_const.mul ((h.rect_smooth hz n).inv (h.rect_pos hz).ne')

theorem log_weight_smooth (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ContDiffAt ℝ n (fun x => -Real.log (levelWeight L R f x)) z :=
  ((h.weight_smooth hz n).log (h.weight_pos hG hg hz).ne').neg

end LevelChart
end KS.Decay
