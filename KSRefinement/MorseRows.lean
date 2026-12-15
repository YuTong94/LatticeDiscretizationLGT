import KSRefinement.MorseSmooth

/-!
# Weighted Lipschitz bounds for the Morse average

For two displacements the Hessian difference carries a factor of the
segment parameter. Thus the scalar weight costs at most one.
-/
noncomputable section
namespace KS.Flat
open Decay Metric Set Filter Topology MeasureTheory
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
  {x v : I → ℝ} {f : (I → ℝ) → ℝ} {a η U V : ℝ}

omit [PseudoMetricSpace I] in
private theorem morse_path_cont (hf : ∀ y, ‖y‖ ≤ 2*a → ∀ n : ℕ, ContDiffAt ℝ n f y)
    (hx : ‖x‖ ≤ a) (hv : ‖v‖ ≤ a) (i j : I) :
    ContinuousOn (fun t : ℝ => morseWeight t * hessian f (x+t • v) i j) (Icc (0:ℝ) 1) := by
  intro t ht
  have hh := (hessian_smooth (hf _ (within_twice hx hv ht)) i j 0).continuousAt
  exact (continuous_morseWeight.continuousAt.mul (hh.comp (f := fun s : ℝ => x+s • v)
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))).continuousWithinAt

theorem morse_rows (hf : ∀ y, ‖y‖ ≤ 2*a → ∀ n : ℕ, ContDiffAt ℝ n f y)
    (hx : ‖x‖ ≤ a) (h : RowControl id id (closedBall 0 (2*a)) η U V (hessian f)) :
    RowControl id id (closedBall 0 a) η (2*U) V (morseMatrix f x) := by
  let A (y : I → ℝ) (t : ℝ) := morseWeight t • hessian f (x+t • y)
  have hc {y : I → ℝ} (hy : y ∈ closedBall 0 a) (i j : I) :
      ContinuousOn (fun t => A y t i j) (Icc (0:ℝ) 1) :=
    morse_path_cont hf hx (mem_closedBall_zero_iff.mp hy) i j
  have hw {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ morseWeight t :=
    mul_nonneg zero_le_two (sub_nonneg.mpr ht.2)
  have hm {y : I → ℝ} (hy : y ∈ closedBall 0 a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      x + t • y ∈ closedBall (0:I → ℝ) (2*a) :=
    mem_closedBall_zero_iff.mpr (within_twice hx (mem_closedBall_zero_iff.mp hy) ht)
  refine ⟨mul_nonneg zero_le_two h.size,h.slope,?_,?_⟩
  · intro y hy
    refine integrated_rows (A y) (hc hy) ?_
    intro t ht
    exact ((h.bound _ (hm hy ht)).smul (hw ht)).mono
      (mul_le_mul_of_nonneg_right (by unfold morseWeight; linarith [ht.1]) h.size)
  intro y hy z hz
  have he : morseMatrix f x z - morseMatrix f x y =
      Matrix.of (fun i j => ∫ t in (0:ℝ)..1, (A z t - A y t) i j) := by
    ext i j
    rw [Matrix.of_apply]
    simp only [Matrix.sub_apply]
    rw [intervalIntegral.integral_sub]
    · rfl
    · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hc hz i j)
    · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hc hy i j)
  rw [he]
  refine integrated_rows (fun t => A z t - A y t)
    (fun i j => (hc hz i j).sub (hc hy i j)) ?_
  intro t ht
  dsimp only [A]
  rw [← smul_sub]
  apply ((h.change _ (hm hy ht) _ (hm hz ht)).smul (hw ht)).mono
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  have hl : morseWeight t*t ≤ 1 := by unfold morseWeight; nlinarith [sq_nonneg (t-1/2)]
  calc
    _ = (morseWeight t*t)*(V*‖z-y‖) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg h.slope (norm_nonneg _)) hl

end KS.Flat
