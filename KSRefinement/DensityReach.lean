import KSRefinement.SmoothPolynomial

/-!
# Exponential localization of a rooted trial polynomial

At any real cutoff the long loops form a new coefficient array at
half the original spatial exponent. Its norm is exponentially small.
The rest depends only on the links strictly inside the chosen ball.
-/
noncomputable section
namespace KS
open Axial Rooted Cover Real Finset
open scoped Classical

theorem Axial.density_tail {k : ℕ} {μ : ℝ} (hm : 0 < μ) (R : ℝ) (v : Coeff Component k) :
    ∃ w : Coeff Component k, ‖w‖ ≤ ‖v‖ * (exp (μ/2) * exp (-(μ/2)*R)) ∧
      ∀ z U V, (∀ e : Edge, (size (e.1-z):ℝ) < R → U e = V e) →
        density μ v z U - density (μ/2) w z U =
        density μ v z V - density (μ/2) w z V := by
  let f (i : Tuple k) := if R ≤ (rangeOf i:ℝ) + 1 then v i * exp (-(μ/2) * rangeOf i) else 0
  let c := exp (μ/2) * exp (-(μ/2)*R)
  have hc : 0 ≤ c := by unfold c; positivity
  have he (i : Tuple k) : |f i| ≤ |v i| * c := by
    unfold f
    split
    · rename_i hi
      rw [abs_mul,abs_of_pos (exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [show c = _ from (exp_add _ _).symm,exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hi hm.le]
    rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) hc
  have hs := (summable_array v).mul_right c
  have hf := Summable.of_nonneg_of_le (fun i => abs_nonneg (f i)) he hs
  let w : Coeff Component k := ⟨f,memℓp_gen (by simpa using hf)⟩
  refine ⟨w,?_,?_⟩
  · rw [norm_array,norm_array,← tsum_mul_right]
    exact hf.tsum_le_tsum he hs
  intro z U V huv
  have hz := summable hm v z []
  have ht := summable (half_pos hm) w z []
  unfold density series
  rw [← (hz U).tsum_sub (ht U),← (hz V).tsum_sub (ht V)]
  refine tsum_congr fun i => ?_
  change v i * (weight μ rangeOf i)⁻¹ * monomial z i U -
      f i * (weight (μ/2) rangeOf i)⁻¹ * monomial z i U =
    v i * (weight μ rangeOf i)⁻¹ * monomial z i V -
      f i * (weight (μ/2) rangeOf i)⁻¹ * monomial z i V
  by_cases hi : R ≤ (rangeOf i:ℝ) + 1
  · have hw : f i * (weight (μ/2) rangeOf i)⁻¹ = v i * (weight μ rangeOf i)⁻¹ := by
      rw [show f i = _ from ite_eq_left hi,weight,weight,mul_assoc,← exp_neg,← exp_neg,← exp_add]
      congr 2
      ring
    rw [hw,sub_self,sub_self]
  have h := monomial_reach z i U V fun e he =>
    huv e (lt_of_le_of_lt (by exact_mod_cast he) (not_le.mp hi))
  rw [h]

namespace Trial
open Iteration Block
local instance : Fintype (Degree 5) := Fintype.ofFinite _

theorem root_tail {μ D : ℝ} (hm : 0 < μ) (R : ℝ) {v : Jets} (hv : ∀ d, ‖v d‖ ≤ D) :
    ∃ w : Jets, (∀ d, ‖w d‖ ≤ D * (exp (μ/2) * exp (-(μ/2)*R))) ∧
      ∀ t z U V, (∀ e : Edge, (size (e.1-z):ℝ) < R → U e = V e) →
        scaledRoot μ t v z U - scaledRoot (μ/2) t w z U =
        scaledRoot μ t v z V - scaledRoot (μ/2) t w z V := by
  choose w hw he using fun d => density_tail hm R (v d)
  refine ⟨w,fun d => (hw d).trans (mul_le_mul_of_nonneg_right (hv d) (by positivity)),?_⟩
  intro t z U V h
  simp only [scaledRoot,← sum_sub_distrib,← mul_sub]
  exact sum_congr rfl fun d _ => congrArg (t^d.ell * ·) (he d z U V h)

end Trial
end KS
