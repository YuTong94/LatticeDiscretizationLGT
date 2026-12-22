import KSRefinement.DecayBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Changes of the constrained Hessian on a product ball, §§4.3–4.5

The parameter t follows the segment from the base to a displacement of sup
norm at most r. At each t the third derivative, contracted with the
displacement, has row sum at most D*r. Testing a whole row against a fixed
signed weight avoids assuming a bound on sums of entrywise suprema in t.
The same bounds apply to the averaged matrix in the Morse map (8).
-/

noncomputable section
namespace KS.Decay
open Finset MeasureTheory Real Set

variable {X : Type} [Fintype X] [PseudoMetricSpace X]
variable {μ C D r g : ℝ} {A B : Matrix X X ℝ} {H : ℝ → Matrix X X ℝ}

private theorem testRow (h : Rows μ C A) (i : X) (w : X → ℝ)
    (hw : ∀ j, |w j| ≤ exp (μ * dist i j)) :
    |∑ j, w j * A i j| ≤ C := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h i))
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw j) (abs_nonneg _)

private theorem ofTest (h : ∀ i (w : X → ℝ), (∀ j, |w j| ≤ exp (μ * dist i j)) →
    ∑ j, w j * A i j ≤ C) : Rows μ C A := by
  intro i
  let w := fun j => if 0 ≤ A i j then exp (μ * dist i j) else -exp (μ * dist i j)
  refine le_trans (le_of_eq ?_) (h i w ?_)
  · refine sum_congr rfl (fun j _ => ?_)
    by_cases hj : 0 ≤ A i j
    · simp [w, hj, abs_of_nonneg hj]
    · simp [w, hj, abs_of_neg (lt_of_not_ge hj)]
  · intro j
    unfold w
    split <;> simp [abs_of_pos (exp_pos _)]

/-- Perturbation in an exponentially weighted row norm controls the quadratic
form directly. A symmetric perturbation gives the same column estimate. -/
theorem chartPerturb (hμ : 0 ≤ μ) (rows : Rows μ C A) (gap : Gap g A)
    (sym : ∀ i j, (B-A) i j = (B-A) j i) (h : Rows μ D (B-A)) :
    Rows μ (C+D) B ∧ Gap (g-D) B := by
  constructor
  · intro i
    refine le_trans ?_ (add_le_add (rows i) (h i))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_add, Matrix.sub_apply]
    exact mul_le_mul_of_nonneg_left
      (by linarith [abs_sub_abs_le_abs_sub (B i j) (A i j)]) (exp_pos _).le
  · intro v
    let e := B - A
    have row (i : X) : ∑ j, |e i j| ≤ D := by
      refine le_trans ?_ (h i)
      exact sum_le_sum fun j _ => le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg hμ dist_nonneg))
    have s₁ : ∑ i, ∑ j, |e i j| * v i ^ 2 ≤ D * mass v := by
      rw [mass, Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
    have s₂ : ∑ i, ∑ j, |e i j| * v j ^ 2 ≤ D * mass v := by
      rw [sum_comm]
      refine le_trans (le_of_eq ?_) s₁
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        congrArg (fun a : ℝ => |a| * v i ^ 2) (sym j i)
    have hq : 2 * (quad A v - quad B v) ≤
        (∑ i, ∑ j, |e i j| * v i ^ 2) + ∑ i, ∑ j, |e i j| * v j ^ 2 := by
      unfold quad
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have hp := mul_nonneg (abs_nonneg (e i j)) (sq_nonneg (|v i| - |v j|))
      have he := neg_le_abs (v i * e i j * v j)
      rw [abs_mul, abs_mul] at he
      rw [sub_sq, sq_abs, sq_abs] at hp
      have hid : v i * A i j * v j - v i * B i j * v j = -(v i * e i j * v j) := by
        simp only [e, Matrix.sub_apply]
        ring
      rw [hid]
      linarith only [he, hp]
    linarith only [s₁, s₂, hq, gap v]

/-- The derivative matrix is a directional derivative, evaluated separately
at each segment parameter. No matrix inverse or gap enters this hypothesis. -/
structure Segment (H : ℝ → Matrix X X ℝ) (μ D r : ℝ) where
  nonneg : 0 ≤ D
  velocity : ℝ → Matrix X X ℝ
  deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
    HasDerivWithinAt (fun u => H u i j) (velocity t i j) (Icc (0 : ℝ) 1) t
  bound : ∀ t ∈ Icc (0 : ℝ) 1, Rows μ (D*r) (velocity t)
  symm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, H t i j = H t j i


/-- A third-derivative tensor with a weighted row bound contracts with a
displacement bounded coordinatewise by r. The estimate is independent of
the number of displacement coordinates, and r can be zero. -/
def Segment.ofTensor {Y : Type} [Fintype Y]
    (z : Y → ℝ) (T : ℝ → X → X → Y → ℝ)
    (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hz : ∀ k, |z k| ≤ r)
    (hT : ∀ t ∈ Icc (0:ℝ) 1, ∀ i,
      ∑ j, ∑ k, exp (μ * dist i j) * |T t i j k| ≤ D)
    (hderiv : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun u => H u i j) (∑ k, T t i j k * z k) (Icc (0:ℝ) 1) t)
    (hsymm : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, H t i j = H t j i) :
    Segment H μ D r where
  nonneg := hD
  velocity t := Matrix.of fun i j => ∑ k, T t i j k * z k
  deriv := hderiv
  symm := hsymm
  bound t ht i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hT t ht i) hr)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [Matrix.of_apply]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (exp_pos _).le) ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz k) (mul_nonneg (exp_pos _).le (abs_nonneg _))


/-- The previous construction applies directly to the Fréchet derivative of
a matrix-valued field along a line segment in a finite product of reals.
For the classical action, A is the Hessian and dA is its third derivative. -/
def Segment.ofDifferential {Y : Type} [Fintype Y] [DecidableEq Y]
    (A : (Y → ℝ) → Matrix X X ℝ) (m z : Y → ℝ)
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hz : ∀ k, |z k| ≤ r)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, DifferentiableAt ℝ
      (fun p => A p i j) (m + t • z))
    (hrow : ∀ t ∈ Icc (0:ℝ) 1, ∀ i,
      ∑ j, ∑ k, exp (μ * dist i j) *
        |fderiv ℝ (fun p => A p i j) (m + t • z) (Pi.single k 1)| ≤ D)
    (hsymm : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, A (m + t • z) i j = A (m + t • z) j i) :
    Segment (fun t => A (m + t • z)) μ D r := by
  let dA := fun (t : ℝ) i j => fderiv ℝ (fun p => A p i j) (m + t • z)
  refine Segment.ofTensor z (fun t i j k => dA t i j (Pi.single k 1)) hr hD hz hrow ?_ hsymm
  intro t ht i j
  have hline : HasDerivAt (fun u : ℝ => m + u • z) z t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const z).const_add m
  have hcomp := (hd t ht i j).hasFDerivAt.comp_hasDerivAt t hline
  have hvec : ∑ k, z k • (Pi.single k (1:ℝ) : Y → ℝ) = z := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have he : ∑ k, dA t i j (Pi.single k 1) * z k = dA t i j z := by
    have h := congrArg (dA t i j) hvec
    rw [map_sum] at h
    refine Eq.trans (sum_congr rfl ?_) h
    intro k _
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [he]
  exact hcomp.hasDerivWithinAt

/-- The Hessian in (8). -/
def morseAverage {Y : Type} (K : ℝ → Matrix Y Y ℝ) : Matrix Y Y ℝ :=
  Matrix.of fun i j => ∫ t in (0:ℝ)..1, 2*(1-t)*K t i j

namespace Segment
variable (s : Segment H μ D r)
include s

theorem diff_rows (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Rows μ (D*r) (H t - H 0) := by
  apply ofTest
  intro i w hw
  let f := fun u => ∑ j, w j * H u i j
  let df := fun u => ∑ j, w j * s.velocity u i j
  have hd : ∀ u ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (df u) (Icc (0:ℝ) 1) u := by
    intro u hu
    exact HasDerivWithinAt.fun_sum (A := fun j z => w j * H z i j)
      (fun j _ => (s.deriv u hu i j).const_mul _)
  have hb : ∀ u ∈ Ico (0:ℝ) 1, ‖df u‖ ≤ D*r := by
    intro u hu
    rw [Real.norm_eq_abs]
    exact testRow (s.bound u (Ico_subset_Icc_self hu)) i w hw
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ht
  rw [Real.norm_eq_abs, sub_zero] at h
  simp only [Matrix.sub_apply, mul_sub, sum_sub_distrib]
  exact (le_abs_self (f t - f 0)).trans (h.trans
    (mul_le_of_le_one_right (mul_nonneg s.nonneg hr) ht.2))

theorem endpoint_symm (i j : X) : H 1 i j = H 1 j i :=
  s.symm 1 (right_mem_Icc.mpr zero_le_one) i j

theorem endpoint (hμ : 0 ≤ μ) (hr : 0 ≤ r) (rows : Rows μ C (H 0)) (gap : Gap g (H 0)) :
    Rows μ (C+D*r) (H 1) ∧ Gap (g-D*r) (H 1) := by
  apply chartPerturb hμ rows gap _ (s.diff_rows hr (right_mem_Icc.mpr zero_le_one))
  intro i j
  simp only [Matrix.sub_apply, s.endpoint_symm i j, s.symm 0 (left_mem_Icc.mpr zero_le_one) i j]

theorem average_symm (i j : X) : morseAverage H i j = morseAverage H j i := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  exact fun t ht => congrArg (fun a => 2 * (1-t)*a) (s.symm t ht i j)

omit s in
private theorem weight_mass : ∫ t in (0:ℝ)..1, 2*(1-t) = 1 := by
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  norm_num

/-- Unit mass of the nonnegative Morse weight allows exactly the same
perturbation bound for the averaged and terminal Hessians. -/
theorem average_diff_rows (hr : 0 ≤ r) : Rows μ (D*r) (morseAverage H - H 0) := by
  apply ofTest
  intro i w hw
  let f := fun j (t : ℝ) => w j * (2*(1-t) * H t i j)
  let k := ∑ j, w j * H 0 i j
  have hf (j : X) : ContinuousOn (f j) (uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id)).mul
      (show ContinuousOn (fun t => H t i j) (Icc (0:ℝ) 1) from
        fun t ht => (s.deriv t ht i j).continuousWithinAt))
  have hg : ContinuousOn (fun t => ∑ j, f j t) (uIcc (0:ℝ) 1) :=
    continuousOn_finsetSum _ (fun j _ => hf j)
  have hu : IntervalIntegrable (fun t => 2*(1-t)*(D*r+k)) volume (0:ℝ) 1 :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      continuous_const).intervalIntegrable _ _
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∑ j, f j t ≤ 2*(1-t)*(D*r+k) := by
    have ht' := (le_abs_self _).trans (testRow (s.diff_rows hr ht) i w hw)
    simp only [Matrix.sub_apply, mul_sub, sum_sub_distrib] at ht'
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mp ht') (mul_nonneg zero_le_two (sub_nonneg.mpr ht.2)))
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun j _ => mul_left_comm _ _ _)
  have he := intervalIntegral.integral_mono_on zero_le_one hg.intervalIntegrable hu hp
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hf j).intervalIntegrable),
    intervalIntegral.integral_mul_const, weight_mass, one_mul] at he
  simp only [Matrix.sub_apply, mul_sub, sum_sub_distrib]
  rw [sub_le_iff_le_add]
  simp only [f, intervalIntegral.integral_const_mul] at he
  exact he

theorem average (hμ : 0 ≤ μ) (hr : 0 ≤ r) (rows : Rows μ C (H 0)) (gap : Gap g (H 0)) :
    Rows μ (C+D*r) (morseAverage H) ∧ Gap (g-D*r) (morseAverage H) := by
  apply chartPerturb hμ rows gap _ (s.average_diff_rows hr)
  intro i j
  simp only [Matrix.sub_apply, s.average_symm i j, s.symm 0 (left_mem_Icc.mpr zero_le_one) i j]

end Segment

end KS.Decay
