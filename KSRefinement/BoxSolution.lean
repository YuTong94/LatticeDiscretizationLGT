import KSRefinement.BoxProjection
import KSRefinement.InteriorLipschitz

/-!
# Interior stability of the actual nonlinear constrained lift

Copy an exact solution into the first torus and set it to zero outside
the box. Its constraint residual vanishes in the interior. The weighted
inverse estimate controls the change needed to restore both equations.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay Real Finset Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R η C D r g θ L U : ℝ} {B V : Links}
  {x a : Source N T k → ℝ} {w b : Source M P k → ℝ}

theorem matches_copy (hz : Fits N T R) (hy : Fits M P R) (w : Source M P k → ℝ) :
    Matches z y R ((fineMap k z y hz hy).mat *ᵥ w) w := by
  intro i hi
  rw [Decay.BoxMap.mulVec_apply,ite_eq_left hi]
  rfl

def boundaryCost (η : ℝ) := exp (η*4) * (coordCost * 2)

theorem boundaryCost_nonneg (η : ℝ) : 0 ≤ boundaryCost η :=
  mul_nonneg (exp_pos _).le (mul_nonneg coordCost_nonneg zero_le_two)

omit [NeZero N] [NeZero T] in
theorem hard_abs (B : Links) (x : Source N T k → ℝ) (i : Target N T) :
    |Flat.hard N T k B x i| ≤ coordCost * 2 := by
  rw [← Real.norm_eq_abs,Flat.hard,Cube.constraint]
  refine (norm_le_pi_norm _ _).trans ((angle_le _).trans ?_)
  exact mul_le_mul_of_nonneg_left (gap_le _) coordCost_nonneg

theorem Agrees.residual (h : Agrees z y R B V) (hz : Fits N T R) (hy : Fits M P R)
    (hb : Repeats N T B) (hv : Repeats M P V) (hη : 0 ≤ η)
    (hw : Flat.hard M P k V w = 0) :
    InteriorError (coarsePos N T) (Flat.position z) R η (boundaryCost η)
      (Flat.hard N T k B ((fineMap k z y hz hy).mat *ᵥ w)) := by
  intro i
  by_cases hi : dist (Flat.position z) (coarsePos N T i) + 4 ≤ R
  · rw [h.hard hz (matches_copy hz hy w) hb hv i hi,hw,Pi.zero_apply,abs_zero,mul_zero]
    exact boundaryCost_nonneg _
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show clearance (Flat.position z) R (coarsePos N T i) ≤ 4 from
      max_le (by norm_num) (by linarith)) hη)) (hard_abs _ _ _) (abs_nonneg _) (exp_pos _).le

def solveCost (η C D U r L : ℝ) :=
  2 * (D * L + kernelCost η C D * (U+r) + D * boundaryCost η)

theorem Agrees.solve (h : Agrees z y R B V) (hz : Fits N T R) (hy : Fits M P R)
    (hb : Repeats N T B) (hv : Repeats M P V)
    (hx : BaseRows N T k C B) (hw : BaseRows M P k C V)
    (hu : HardChart N T k B r g θ D) (ht : HardChart M P k V r g θ D)
    (hη : 0 ≤ η) (hl : η ≤ 1) (hm : η ≤ θ) (hc : 0 < C) (hL : 0 ≤ L)
    (ha : ‖a‖ ≤ r) (hb' : ‖b‖ ≤ r) (hU : ‖w‖ ≤ U)
    (he : Flat.hard N T k B a = 0) (he' : Flat.hard M P k V b = 0)
    (hg : hardKernel N T k B *ᵥ a = hardKernel N T k B *ᵥ x)
    (hg' : hardKernel M P k V *ᵥ b = hardKernel M P k V *ᵥ w)
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (x - (fineMap k z y hz hy).mat *ᵥ w)) :
    InteriorError (finePos N T k) (Flat.position z) R η (solveCost η C D U r L)
      (a - (fineMap k z y hz hy).mat *ᵥ b) := by
  let F := fineMap k z y hz hy
  let K := hardKernel N T k B
  let H := hardKernel M P k V
  have hk := (h.kernel_transfer hz hy hb hv hx hw hu ht hη hl hm hc).2
  have hh := (h.residual hz hy hb hv hη he').mulVec hu.bound.sectionRows hη hm
    (boundaryCost_nonneg η)
  have hd := InteriorRows.apply hk ((norm_sub_le w b).trans (add_le_add hU hb'))
  have hn := ((hi.mulVec hu.kernelRows hη hm hL).add hd).sub hh
  have eq : K *ᵥ (x - F.mat *ᵥ w) + defect F.mat F.mat K H *ᵥ (w-b) =
      K *ᵥ x - K *ᵥ (F.mat *ᵥ b) := by
    rw [defect,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      Matrix.mulVec_sub H w b,show H *ᵥ b = H *ᵥ w from hg',sub_self,Matrix.mulVec_zero,
      sub_zero,Matrix.mulVec_sub F.mat w b,← Matrix.mulVec_add,sub_add_sub_cancel,
      Matrix.mulVec_sub]
  have hD := hu.cost
  have hK := kernelCost_pos η hc hD
  have hpos := (norm_nonneg w).trans hU
  have hr := hu.chart.radius
  have hp := boundaryCost_nonneg η
  unfold solveCost
  refine hu.chart.interior ha ((F.mul_norm _).trans hb') hη hm (by positivity) ?_
  rw [(rectify_iff _ _ hu.chart.right a x).mpr ⟨he,hg⟩,rectify_eq,← sub_sub]
  rw [eq] at hn
  exact hn

end KS.Tile.Box
