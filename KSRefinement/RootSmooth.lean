import KSRefinement.SquareSmooth

/-!
# Differentiating the actual positive square root

Continuity follows from the equation comparing two different roots.
The local inverse of squaring then agrees with our positive choice on
the given family. No positivity assumption on off-family perturbations
of the matrix entries is necessary.
-/
noncomputable section
namespace KS.Decay
open Filter Topology
open scoped Matrix

variable {X : Type} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {η U D ρ G W : ℝ} {S H : E → Matrix X X ℝ} {x : E}

namespace RootControl
variable (h : RootControl X η U D ρ G W)
  (hs : ∀ᶠ y in 𝓝 x, RootBound η U D (S y))
  (he : ∀ᶠ y in 𝓝 x, S y*S y = H y)

include h hs he

omit [NormedSpace ℝ E] in
theorem continuous (hc : ContinuousAt (entries ∘ H) x) :
    ContinuousAt (entries ∘ S) x := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun y => W*‖entries (H y) - entries (H x)‖) (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero] using! (tendsto_const_nhds (x := W)).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp hc)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hs,he] with y hy hy'
  have hd : sylvester (S y) (S x) *ᵥ entries (S y - S x) =
      entries (H y) - entries (H x) := by
    rw [sylvester_matrix,transpose_posDef hs.self_of_nhds.pos,Matrix.mul_sub,Matrix.sub_mul,
      sub_add_sub_cancel,hy',he.self_of_nhds]
    rfl
  change ‖entries (S y - S x)‖ ≤ _
  rw [h.solve hy hs.self_of_nhds hd]
  exact (h.inverse _ _ hy hs.self_of_nhds).sup_bound
    (mul_nonneg (by norm_num) h.rate.le) h.cost.le _

theorem smooth (hc : ∀ n : ℕ, ContDiffAt ℝ n (entries ∘ H) x) :
    ∀ n : ℕ, ContDiffAt ℝ n (entries ∘ S) x := by
  have hp := hs.self_of_nhds
  have hg := (hp.pair hp h.exponent.le h.invSize).1
  have hd := h.invSize
  refine smooth_lift (g := matrixSquare) (hg.mul_inv (by positivity))
    (hg.inv_mul (by positivity)) (matrixSquare_smooth _) (matrixSquare_derivative
      (transpose_posDef hp.pos)) (h.continuous hs he (hc 0).continuousAt) ?_
  intro n
  apply (hc n).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact congrArg entries hy

theorem derivative (hc : ∀ n : ℕ, ContDiffAt ℝ n (entries ∘ H) x) (v : E) :
    sylvester (S x) (S x) *ᵥ fderiv ℝ (entries ∘ S) x v =
      fderiv ℝ (entries ∘ H) x v := by
  have hd := ((h.smooth hs he hc 1).differentiableAt (by simp)).hasFDerivAt
  have ha := (matrixSquare_derivative (transpose_posDef hs.self_of_nhds.pos)).comp x hd
  have heq : entries ∘ H =ᶠ[𝓝 x] matrixSquare ∘ (entries ∘ S) := by
    filter_upwards [he] with y hy
    exact congrArg entries hy.symm
  rw [(ha.congr_of_eventuallyEq heq).fderiv]
  rfl

end RootControl
end KS.Decay
