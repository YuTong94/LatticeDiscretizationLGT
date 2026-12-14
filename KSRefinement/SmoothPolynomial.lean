import KSRefinement.ClippedLinks
import KSRefinement.TrialExpansion

/-!
# Fréchet bounds for the actual retained polynomial

The degree sum is finite and the estimate is uniform in the root, all
periods and arbitrary background holonomies. The volume factor enters
only after summing the roots.
-/
noncomputable section
namespace KS
open Axial Block Iteration Cover Finset
open scoped Classical
local instance : Fintype (Degree 5) := Fintype.ofFinite _

namespace Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {a A : ℝ} {f : E → ℝ}

theorem Bound.fixed (hf : Bound n f A a) : Bound n f (A*(1+a)^n) 1 := by
  have ha := hf.rate
  have hA := hf.amplitude
  refine ⟨by positivity, zero_le_one, hf.smooth, fun j hj x => (hf.estimate j hj x).trans ?_⟩
  rw [one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ha (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right ha) hj)) hA

theorem Bound.sum {I : Type} (s : Finset I) (f : I → E → ℝ) (c : I → ℝ)
    (h : ∀ i ∈ s, Bound n (f i) (c i) 1) :
    Bound n (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, c i) 1 := by
  refine ⟨sum_nonneg fun i hi => (h i hi).amplitude, zero_le_one,
    ContDiff.sum (fun i hi => (h i hi).smooth),?_⟩
  intro j hj x
  have he (i) (hi : i ∈ s) : ContDiff ℝ j (f i) :=
    (h i hi).smooth.of_le (by exact_mod_cast hj)
  rw [iteratedFDeriv_sum he,Finset.sum_apply,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).estimate j hj _)

end Smooth
namespace Trial
open Smooth

def scaledRoot (μ t : ℝ) (v : Jets) (z : Site) (U : Links) :=
  ∑ d, t^d.ell * density μ (v d) z U

theorem split_polynomial {N T : ℕ} [NeZero N] [NeZero T] (μ t : ℝ)
    (v : Jets) (U : SpaceTime N T) :
    polynomial μ t U v = ∑ z : Grid.Point N T, scaledRoot μ t v (Grid.site z) (Grid.lift U) := by
  simp only [polynomial,piece,sector,mul_sum,scaledRoot]
  rw [sum_comm]

theorem root_derivatives {μ : ℝ} (hm : 0 < μ) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {U : E → Links}, Controlled n U a → ∀ {B : ℝ} {v : Jets}, (∀ d, ‖v d‖ ≤ B) →
        ∀ {t : ℝ}, |t| ≤ 1 → ∀ z, Bound n (fun y => scaledRoot μ t v z (U y)) (B*C) 1 := by
  choose b hb h using fun k => density_bound hm n k
  let c (d : Degree 5) := b d.k * (1 + d.k*6*a)^n
  have hc (d) : 0 ≤ c d := mul_nonneg (hb _).le (by positivity)
  refine ⟨∑ d, c d,sum_nonneg fun i _ => hc i,?_⟩
  intro E _ _ U hu B v hv t ht z
  rw [mul_sum]
  refine Bound.sum univ (fun d y => t^d.ell * density μ (v d) z (U y))
    (fun d => B*c d) ?_
  intro d _
  have hd := (Bound.const (E := E) n (t^d.ell)).mul (h d.k hu (v d) z).fixed
  have he : ‖t^d.ell‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) ht
  rw [zero_add] at hd
  refine hd.mono ((mul_le_of_le_one_left (by have := hb d.k; positivity) he).trans ?_) le_rfl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv d) (hc d)

end Trial
end KS
