import KSRefinement.RowVelocity
import KSRefinement.Morse

/-!
# A spectral estimate for the actual index set

One choice of exponent controls all resolvents, the two square roots
and the logarithm. It applies to the averaged Hessian as well.
-/
noncomputable section
namespace KS.Flat
open Decay Metric Axial Block
open scoped Matrix Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}
  {B : Links} {A : Interaction S} {m : ℕ} {t δ d r θ U V D M b η W : ℝ}

@[instance_reducible] def fineMetric (N T k : ℕ) [NeZero N] [NeZero T] : PseudoMetricSpace (Source N T k) :=
  PseudoMetricSpace.induced (finePos N T k) inferInstance

def fineFunctions (N T k : ℕ) [NeZero N] [NeZero T] (η W b U : ℝ)
    (H : Matrix (Source N T k) (Source N T k) ℝ) : Prop :=
  letI := fineMetric N T k
  Functions η W b U H

def FineSpectrum (k : ℕ) (θ U b η W : ℝ) : Prop :=
  ∀ N T, ∀ [NeZero N] [NeZero T], ∀ H : Matrix (Source N T k) (Source N T k) ℝ,
    (∀ i j, H i j = H j i) → Gap b H → ExpRows (finePos N T k) (finePos N T k) θ U H →
    fineFunctions N T k η W b U H

theorem fine_spectrum (k : ℕ) (hθ : 0 < θ) (hu : 0 ≤ U) (hb : 0 < b) :
    ∃ η W : ℝ, 0 < η ∧ η ≤ θ/2 ∧ 0 < W ∧ FineSpectrum k θ U b η W := by
  obtain ⟨q,hq,hq',hs⟩ := choose_fraction hb U
  have hη : 0 < q*θ/2 := by positivity
  obtain ⟨W,hw,hv⟩ := fine_growth k hη
  have hη' : q*θ/2 ≤ θ/2 := by nlinarith
  refine ⟨q*θ/2,W,hη,hη',hw,?_⟩
  intro N T _ _ H symm gap rows
  let := fineMetric N T k
  have hr : Rows θ U H := rows
  have he : Controlled (q*θ/2) W b H := by
    intro u hu'
    exact ⟨(gap.shifted u).mul_inv (by linarith), (gap.shifted u).inv_mul (by linarith),
      resolvent_rows gap hb symm hr hθ.le hq.le hq' hs (fun i => hv N T (finePos N T k i)) hu'⟩
  exact he.functions hb hw hη.le hu (hr.restrict (hη'.trans (half_le_self hθ.le))) gap symm

theorem reference_symm (N T k : ℕ) [NeZero N] [NeZero T] (B : Links)
    (A : Interaction S) (hA : A.Regular) (m : ℕ) (ht : |t| ≤ 1) :
    (referenceHessian N T k B (freeEnergy A m t B))ᵀ =
      referenceHessian N T k B (freeEnergy A m t B) := by
  have hh := hessian_symm (freeEnergy_smooth A hA m 2 ht B
    (z := (0 : Source N T k → ℝ)) (by norm_num))
  simp only [referenceHessian,flatHessian,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.transpose_transpose,hh,Matrix.mul_assoc]

theorem EnergyBounds.gap (h : EnergyBounds N T k B A m t δ r d θ U V D M)
    (hA : A.Regular) (ht : |t| ≤ 1) (hθ : 0 ≤ θ)
    (hf : Gap b (referenceHessian N T k B (freeEnergy A m t B)))
    {y : Source N T k → ℝ} (hy : ‖y‖ ≤ d) :
    Gap (b-(V*‖y‖+D*δ)) (hessian (constrainedEnergy A m t B r) y) := by
  let := fineMetric N T k
  have hs := hessian_symm (h.regular y hy 2)
  have hr := reference_symm N T k B A hA m ht
  refine (chartPerturb hθ (h.reference_rows ((norm_nonneg y).trans hy)) hf ?_
    (h.hessian_close hy)).2
  intro i j
  exact congrArg₂ (· - ·) (congrFun (congrFun hs j) i) (congrFun (congrFun hr j) i)

end KS.Flat
