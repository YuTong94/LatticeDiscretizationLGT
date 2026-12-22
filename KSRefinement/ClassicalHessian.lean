import KSRefinement.PolarHessian
import KSRefinement.TrialDerivatives

/-!
# The projected Hessian gap for the true classical energy

Both matrices in this theorem are derivatives of the nonlinear functions.
The constants precede both periods and the microscopic aspect ratio.
-/
noncomputable section
namespace KS.Flat
open Axial Block Filter Topology Decay Finset
open scoped Classical Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def jacobian (f : (I → ℝ) → J → ℝ) (x : I → ℝ) : Matrix J I ℝ :=
  fun i j => fderiv ℝ f x (unit j) i

omit [Fintype J] in
theorem jacobian_apply (f : (I → ℝ) → J → ℝ) (x v : I → ℝ) :
    jacobian f x *ᵥ v = fderiv ℝ f x v := by
  have he : ∑ i, v i • unit i = v := by
    ext j
    simp [unit,Pi.single_apply]
  have hm := congrArg (fderiv ℝ f x) he
  rw [map_sum] at hm
  rw [← hm]
  ext j
  simp only [jacobian,Matrix.mulVec,dotProduct,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}

theorem constraint_jacobian (N T k : ℕ) [NeZero N] [NeZero T] :
    jacobian (hard N T k 1) 0 = constraintMatrix N T k := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [jacobian_apply,hard_derivative]

theorem classical_hessian (A : Interaction S) (hA : A.Regular)
    (N T k r : ℕ) [NeZero N] [NeZero T] :
    let f : (Source N T k → ℝ) → ℝ := trialEnergy A r 0
    f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧ hessian f 0 = gaussianMatrix N T k (2^r) S.c := by
  obtain ⟨_,_,hd⟩ := trial_derivatives A hA 2
  obtain ⟨C,_,h⟩ := trial_bound A hA
  have hf := (hd N T k r 0 (by simp) 0 (by norm_num)).1
  refine hessian_of_cubic (C := C * sites N T k) hf (gaussian_quadratic S.short (by positivity)) ?_
  have hn : Tendsto (fun x : Source N T k → ℝ => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using (continuous_norm.tendsto (0 : Source N T k → ℝ))
  filter_upwards [hn.eventually (gt_mem_nhds logRadius_pos),
    hn.eventually (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num))] with x hx hx'
  exact (h N T k r 0 le_rfl x hx (by linarith only [hx'])).trans_eq (by ring)

theorem derivative_gaps (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ g b : ℝ, 0 < g ∧ 0 < b ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ r : ℕ,
      let L := jacobian (hard N T k 1) 0
      let H := hessian (trialEnergy A r 0) (0 : Source N T k → ℝ)
      Gap g (L * Lᵀ) ∧ Gap b (flatHessian L H) := by
  obtain ⟨g,hg,hL⟩ := uniform_gram k
  obtain ⟨b,hb,hH⟩ := classical_gap S k
  refine ⟨g,b,hg,hb,?_⟩
  intro N T _ _ r
  dsimp only
  rw [constraint_jacobian, (classical_hessian A hA N T k r).2.2]
  exact ⟨hL N T,hH N T r⟩

end KS.Flat
