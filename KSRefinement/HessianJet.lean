import KSRefinement.SlotJet

/-!
# Weighted second derivative of a nonlinear pullback

The derivative of the Jacobian has decay from the output to either
input by symmetry. Splitting the exponent between the two inputs lets
us sum against the free gradient without a factor of the volume.
-/
noncomputable section
namespace KS
open Flat Smooth Decay Filter Topology Real Finset
open scoped Matrix

namespace Decay.KernelCost
variable {Z : Type} [PseudoMetricSpace Z] {B : ℝ}

def halfRate (a : KernelCost) (h : 0 ≤ B) : KernelCost :=
  ⟨a.rate/2,B,half_pos a.pos,h⟩

theorem split (a : KernelCost) (hc : 0 ≤ B) (n : ℕ) (z w v : Z) :
    2^n * min (a.weight v z) (a.weight v w) * B ≤
      2^n * (a.halfRate a.nonneg).weight z v * (a.halfRate hc).weight v w := by
  have hh : min (a.weight v z) (a.weight v w) ≤
      a.size * exp (-(a.rate/2) * dist z v + -(a.rate/2) * dist v w) := by
    rcases le_total (dist z v) (dist v w) with h|h
    · refine (min_le_right ..).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr ?_) a.nonneg)
      linarith [mul_le_mul_of_nonneg_left h a.pos.le]
    · refine (min_le_left ..).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr ?_) a.nonneg)
      rw [dist_comm v z]
      linarith [mul_le_mul_of_nonneg_left h a.pos.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (2:ℝ)^n)) hc).trans_eq ?_
  simp only [weight,halfRate,exp_add]
  ring

def contraction (a : KernelCost) (V : VolumeProfile) (n : ℕ) (hc : 0 ≤ B) :=
  (a.halfRate a.nonneg).product (a.halfRate hc) V n

end Decay.KernelCost

namespace Flat
variable {I J Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [PseudoMetricSpace Z]
  {p : I → Z} {q : J → Z} {V : VolumeProfile} {B : ℝ} {a b : KernelCost}
  {x : I → ℝ} {n : ℕ} {g : (I → ℝ) → J → ℝ}

theorem d2_entry (hg : ContDiffAt ℝ 2 g x) (i j : I) (l : J) :
    fderiv ℝ (fderiv ℝ g) x (unit i) (unit j) l =
      fixedDir (fun y => jacobian g y l j) (unit i) x := by
  let L : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj l
  have hd := L.hasFDerivAt.comp x
    ((ContinuousLinearMap.apply ℝ (J → ℝ) (unit j)).hasFDerivAt.comp x
      (twice hg).hasFDerivAt)
  exact (DFunLike.congr_fun hd.fderiv (unit i)).symm

theorem d2_jet (hg : ContDiffAt ℝ 2 g x)
    (hJ : MatrixJet (n+1) q p a (jacobian g) x) (i j : I) (l : J) :
    AtBound n (fun y => fderiv ℝ (fderiv ℝ g) y (unit i) (unit j) l) x
      (min (a.weight (q l) (p i)) (a.weight (q l) (p j))) := by
  have h1 := (hJ l j).fixedDir_le (unit_norm i).le
  have h2 := (hJ l i).fixedDir_le (unit_norm j).le
  rcases le_total (a.weight (q l) (p i)) (a.weight (q l) (p j)) with h|h
  · rw [min_eq_left h]
    refine h2.congr ?_
    filter_upwards [hg.eventually (by norm_num)] with y hy
    rw [hy.isSymmSndFDerivAt (by norm_num) (unit i) (unit j)]
    exact d2_entry hy _ _ _
  rw [min_eq_right h]
  refine h1.congr ?_
  filter_upwards [hg.eventually (by norm_num)] with y hy
  exact d2_entry hy _ _ _

theorem d2_contraction (hg : ContDiffAt ℝ 2 g x)
    (hJ : MatrixJet (n+1) q p a (jacobian g) x)
    {v : (I → ℝ) → J → ℝ} (hv : AtBound n v x B) (hq : V.Controls q) :
    MatrixJet n p p (a.contraction V n hv.nonneg)
      (fun y => Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ g) y (unit i) (unit j) ⬝ᵥ v y) x := by
  intro i j
  simp only [Matrix.of_apply,dotProduct]
  refine (AtBound.sum (s := univ) fun l _ =>
    (d2_jet hg hJ i j l).mul (hv.proj l)).mono ?_
  exact (sum_le_sum fun l _ => a.split hv.nonneg n (p i) (p j) (q l)).trans
    (KernelCost.convolution hq _ _ n _ _)

variable [DecidableEq J] {f : (J → ℝ) → ℝ}

theorem hessian_pullback_jet (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (hJ : MatrixJet (n+1) q p a (jacobian g) x)
    (hH : MatrixJet n q q b (hessian f ∘ g) x)
    (hv : AtBound n (gradVec f ∘ g) x B) (hq : V.Controls q) :
    MatrixJet n p p (((a.product b V n).product a V n).add (a.contraction V n hv.nonneg))
      (hessian (f ∘ g)) x := by
  have hd := hJ.lower (Nat.le_succ n)
  refine (((hd.transpose.mul hH hq).mul hd hq).add
    (d2_contraction hg hJ hv hq)).congr ?_
  filter_upwards [hg.eventually (by norm_num),hg.continuousAt.eventually
    (hf.eventually (by norm_num))] with y hy hy'
  rw [hessian_comp hy' hy]
  ext i j
  simp only [Function.comp_apply,Matrix.add_apply,Matrix.of_apply,fderiv_grad]

end Flat
end KS
