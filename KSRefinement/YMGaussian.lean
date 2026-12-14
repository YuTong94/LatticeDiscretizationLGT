/-
Adapted from yang-mills-group/OpenAI-YM-20261028, revision
3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/Primitives/CONNECTED_GAUSSIAN_CUMULANTS/Stein.lean.
Apache-2.0. See third_party/OpenAI-YM-20261028/{LICENSE,NOTICE}.
The row calculus, density conversion and integration-by-parts arguments
are ported to 4.19. This version uses independent coordinates of variance t,
derives the density via KS.ProductLaw.piDensity and includes the variance
factor needed in the conditional integration formula.
-/
import KSRefinement.YMProductDensity
import KSRefinement.Reconstruction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The independent coordinates in (8) and (11)
-/

noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

abbrev Row (J : Type) := J → ℝ

def law (J : Type) [Fintype J] (t : ℝ≥0) : Measure (Row J) :=
  Measure.pi fun _ => gaussianReal 0 t

instance (J : Type) [Fintype J] (t : ℝ≥0) : IsProbabilityMeasure (law J t) := by
  unfold law
  infer_instance

variable {J : Type} [Fintype J] {t : ℝ≥0}

theorem law_one : law J 1 = Reconstruction.normals J := rfl

def plane (q : Row J) : Row J →L[ℝ] ℝ :=
  ∑ i, q i • ContinuousLinearMap.proj (R := ℝ) i

def pair (q x : Row J) : ℝ := ∑ i, q i * x i

lemma plane_read (q x : Row J) : plane q x = pair q x := by
  simp [plane, pair, ContinuousLinearMap.sum_apply]

theorem pair_deriv (q x : Row J) : HasFDerivAt (pair q) (plane q) x := by
  rw [← funext (plane_read q)]
  exact ContinuousLinearMap.hasFDerivAt _

lemma pair_comm (q x : Row J) : pair q x = pair x q :=
  sum_congr rfl fun _ _ => mul_comm ..

def squares (x : Row J) : ℝ := ∑ i, x i ^ 2

lemma csq (x y : Row J) : pair x y ^ 2 ≤ squares x * squares y :=
  Finset.sum_mul_sq_le_sq_mul_sq ..

lemma squares_nn (x : Row J) : 0 ≤ squares x := sum_nonneg fun _ _ => sq_nonneg _

lemma squares_deriv (x : Row J) : HasFDerivAt squares ((2:ℝ) • plane x) x := by
  have h (i : J) : HasFDerivAt (𝕜 := ℝ) (fun y : Row J => y i ^ 2)
      ((2:ℝ) • x i • (ContinuousLinearMap.proj i : Row J →L[ℝ] ℝ)) x := by
    have d := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : J => ℝ) i x
    convert d.mul d using 1
    · ext y
      simp [pow_two]
    · simp [two_smul]
  unfold squares plane
  rw [Finset.smul_sum]
  exact HasFDerivAt.sum (fun i _ => h i)

def density (t : ℝ≥0) (x : Row J) : ℝ := ∏ i, gaussianPDFReal 0 t (x i)

theorem density_pos (ht : t ≠ 0) (x : Row J) : 0 < density t x :=
  prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ ht

theorem density_eq (t : ℝ≥0) (x : Row J) :
    density t x = (√(2 * Real.pi * t))⁻¹ ^ Fintype.card J *
      Real.exp ((-(2 * (t : ℝ))⁻¹) * squares x) := by
  unfold density squares
  simp only [gaussianPDFReal_def, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
    card_univ, Finset.mul_sum, Real.exp_sum]
  congr 1
  exact prod_congr rfl fun i _ => by congr 1; ring

theorem law_density (ht : t ≠ 0) :
    law J t = volume.withDensity (fun x => ENNReal.ofReal (density t x)) := by
  haveI : SigmaFinite (volume.withDensity (gaussianPDF 0 t)) := by
    rw [← gaussianReal_of_var_ne_zero _ ht]
    infer_instance
  rw [law, volume_pi]
  simp_rw [gaussianReal_of_var_ne_zero _ ht, density, ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  exact (ProductLaw.piDensity (fun _ : J => volume) (fun _ => gaussianPDF 0 t)
    (fun _ => measurable_gaussianPDF _ _)).symm

theorem density_deriv (t : ℝ≥0) (x : Row J) :
    HasFDerivAt (density t) ((-density t x / (t : ℝ)) • plane x) x := by
  have d := (((squares_deriv x).const_mul (-(2 * (t : ℝ))⁻¹)).exp.const_mul
    ((√(2 * Real.pi * t))⁻¹ ^ Fintype.card J))
  rw [funext (density_eq (J := J) t)]
  convert d using 1
  ext y
  simp
  ring

end KS.Shell
