import KSRefinement.ConstraintForm
import KSRefinement.HardLipschitz

/-!
# Contracting a local second derivative against a bounded multiplier
-/
noncomputable section
namespace KS
open Decay Axial Finset Real
open scoped Matrix Classical

theorem Decay.ExpRows.add {I J Z : Type} [Fintype J] [PseudoMetricSpace Z]
    {p : I → Z} {q : J → Z} {η M D : ℝ} {A B : Matrix I J ℝ}
    (h : ExpRows p q η M A) (hb : ExpRows p q η D B) :
    ExpRows p q η (M+D) (A+B) := by
  intro i
  refine le_trans ?_ (add_le_add (h i) (hb i))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (exp_pos _).le

namespace Flat
variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {q : J → Z} {A G H : ℝ}

abbrev Bilinear (I J : Type) [Fintype I] [Fintype J] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 2 => I → ℝ) (J → ℝ)

def LocalPair (p : I → Z) (q : J → Z) (U : Bilinear I J) :=
  ∀ i j a, U ![unit i,unit j] a ≠ 0 →
    dist (p i) (q a) ≤ 4 ∧ dist (p j) (q a) ≤ 4

def contract (U : Bilinear I J) (w : J → ℝ) : Matrix I I ℝ :=
  fun i j => U ![unit i,unit j] ⬝ᵥ w

variable {U V : Bilinear I J}

theorem contract_sub (U V : Bilinear I J) (w : J → ℝ) :
    contract (U-V) w = contract U w - contract V w := by
  ext i j
  rw [contract,ContinuousMultilinearMap.sub_apply,sub_dotProduct]
  rfl

theorem contract_difference (U : Bilinear I J) (w v : J → ℝ) :
    contract U (w-v) = contract U w - contract U v := by
  ext i j
  rw [contract,dotProduct_sub]
  rfl

theorem LocalPair.sub (h : LocalPair p q U) (hv : LocalPair p q V) : LocalPair p q (U - V) := by
  intro i j a he
  rw [ContinuousMultilinearMap.sub_apply,Pi.sub_apply] at he
  by_cases hh : U ![unit i,unit j] a = 0
  · exact hv i j a fun hz => he (by rw [hh,hz,sub_zero])
  exact h _ _ _ hh

theorem LocalPair.band (h : LocalPair p q U) (w : J → ℝ) :
    Band p p 8 (contract U w) := by
  intro i j he
  by_contra! hh
  refine he (sum_eq_zero fun a _ => ?_)
  change U ![unit i,unit j] a * w a = 0
  by_cases ha : U ![unit i,unit j] a = 0
  · rw [ha,zero_mul]
  obtain ⟨h1,h2⟩ := h _ _ _ ha
  linarith only [hh,h1,h2,dist_triangle_right (p i) (p j) (q a)]

theorem LocalPair.entry (h : LocalPair p q U) (hq : GrowthAt q 1 G)
    (ha : 0 ≤ A) (hu : ‖U‖ ≤ A) (w : J → ℝ) (i j : I) :
    |contract U w i j| ≤ exp ((0+1)*4) * G * A * ‖w‖ := by
  let T : Matrix I J ℝ := fun l => U ![unit l,unit j]
  have hs : Band p q 4 T := fun l a hv => (h l j a hv).1
  have he (l a) : |T l a| ≤ A := by
    have hv := ContinuousMultilinearMap.le_of_opNorm_le hu ![unit l,unit j]
    simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,unit_norm,
      mul_one,Real.norm_eq_abs] using (norm_le_pi_norm _ a).trans hv
  exact (hs.rows hq ha he (le_refl 0)).apply le_rfl w i

def pairCost (H G : ℝ) := exp ((1+1)*8) * H * (exp ((0+1)*4) * G)

theorem LocalPair.rows (h : LocalPair p q U) (hp : GrowthAt p 1 H) (hq : GrowthAt q 1 G)
    (hg : 0 ≤ G) (ha : 0 ≤ A) (hu : ‖U‖ ≤ A) (w : J → ℝ) :
    ExpRows p p 1 (pairCost H G * A * ‖w‖) (contract U w) :=
  ((h.band w).rows hp (by positivity) (h.entry hq ha hu w) zero_le_one).mono
    (by unfold pairCost; exact le_of_eq (by ring))

theorem hard_pair {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {x : Source N T k → ℝ}
    (hf : ContDiffAt ℝ 2 (hard N T k B) x) :
    LocalPair (finePos N T k) (coarsePos N T) (iteratedFDeriv ℝ 2 (hard N T k B) x) := by
  intro i j a ha
  rw [dist_comm,dist_comm _ (coarsePos N T a)]
  exact ⟨le_of_not_gt fun h => ha (hard_slot hf _ _ 0 i rfl h),
    le_of_not_gt fun h => ha (hard_slot hf _ _ 1 j rfl h)⟩

theorem form_eq {f : (I → ℝ) → J → ℝ} {x : I → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (w : J → ℝ) : constraintForm f x w = contract (iteratedFDeriv ℝ 2 f x) w := by
  ext i j
  exact constraintForm_apply hf w i j

end Flat
end KS
