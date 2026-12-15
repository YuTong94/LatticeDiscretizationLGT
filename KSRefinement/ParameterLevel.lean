import KSRefinement.SelectedGraph
import KSRefinement.LevelChart

/-!
# A parameter estimate for the selected level map

Only the joint derivatives of the rectified equation need estimating.
The inverse cost in the dependent variable is at most two.
-/
noncomputable section
namespace KS.Decay
open Filter Topology Smooth
open scoped Matrix
variable {E I J Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [PseudoMetricSpace Z]
  {n : ℕ} {A B r η : ℝ} {x : E} {p : I → Z}
  {L : E → Matrix J I ℝ} {R : E → Matrix I J ℝ}
  {f : E → (I → ℝ) → J → ℝ} {v : E → I → ℝ}

def levelEquation (L : E → Matrix J I ℝ) (R : E → Matrix I J ℝ)
    (f : E → (I → ℝ) → J → ℝ) (v : E → I → ℝ) (q : E × (I → ℝ)) :=
  rectify (L q.1) (R q.1) (f q.1) q.2 - (1-R q.1*L q.1) *ᵥ v q.1

theorem parameter_level_solution {u : E → I → ℝ}
    (hh : ∀ᶠ y in 𝓝 x, LevelChart p (L y) (R y) (f y) r η)
    (hs : ∀ᶠ y in 𝓝 x, ‖u y‖ < r)
    (he : ∀ᶠ y in 𝓝 x, levelEquation L R f v (y,u y) = 0)
    (hx : ‖x‖ ≤ B)
    (hp : AtBound (n+1) (levelEquation L R f v) (x,u x) A) :
    AtBound (n+1) u x (implicitCost A (max B r) 2 (n+1)) := by
  let M := 1 + liftMatrix (L x) (R x) (f x) (u x)
  let T := (Matrix.toLin' M⁻¹).toContinuousLinearMap
  have h := hh.self_of_nhds
  have hr := hs.self_of_nhds
  have hu : Selected (levelEquation L R f v) u x := by
    right
    have hn : ∀ᶠ q : E × (I → ℝ) in 𝓝 (x,u x), ‖q.2‖ < r :=
      continuousAt_snd.norm.eventually (gt_mem_nhds hr)
    filter_upwards [hn,continuousAt_fst.eventually hh,continuousAt_fst.eventually hs,
      continuousAt_fst.eventually he] with q hq hc ht hj
    intro h₀
    exact hc.injective ht.le hq.le ((sub_eq_zero.mp hj).trans (sub_eq_zero.mp h₀).symm)
  have hd (w : I → ℝ) : alongGraph (levelEquation L R f v) u x (0,w) = M *ᵥ w := by
    have hg := (hp.smooth.differentiableAt (by simp)).hasFDerivAt.comp (u x)
      ((hasFDerivAt_const x (u x)).prodMk (hasFDerivAt_id (u x)))
    have hb := (rectify_derivative (L x) (R x) (h.diff hr.le)).sub_const
      ((1-R x*L x) *ᵥ v x)
    exact DFunLike.congr_fun (hg.unique hb) w
  obtain ⟨h₁,h₂,h₃,_⟩ := h.inverse hr.le
  refine selected_bound (T := T) hp he hu ?_ ?_ ?_ (hx.trans (le_max_left ..))
    (hr.le.trans (le_max_right ..))
  · intro w
    rw [hd]
    change M⁻¹ *ᵥ M *ᵥ w = w
    rw [Matrix.mulVec_mulVec,h₂,Matrix.one_mulVec]
  · intro w
    rw [hd]
    change M *ᵥ M⁻¹ *ᵥ w = w
    rw [Matrix.mulVec_mulVec,h₁,Matrix.one_mulVec]
  exact T.opNorm_le_bound zero_le_two (h₃.norm h.decay.le zero_le_two)

theorem parameter_level
    (hh : ∀ᶠ y in 𝓝 x, LevelChart p (L y) (R y) (f y) r η)
    (hs : ∀ᶠ y in 𝓝 x, ‖(1-R y*L y) *ᵥ v y‖ + ‖R y *ᵥ f y 0‖ < r/2)
    (hx : ‖x‖ ≤ B)
    (hp : AtBound (n+1) (levelEquation L R f v)
      (x,levelMap (L x) (R x) (f x) r (v x)) A) :
    AtBound (n+1) (fun y => levelMap (L y) (R y) (f y) r (v y)) x
      (implicitCost A (max B r) 2 (n+1)) := by
  refine parameter_level_solution (u := fun y => levelMap (L y) (R y) (f y) r (v y))
    hh ?_ ?_ hx hp
  · filter_upwards [hh,hs] with y hy ht
    exact (hy.solve ht).1
  filter_upwards [hh,hs] with y hy ht
  exact sub_eq_zero.mpr (hy.forward ht)

end KS.Decay
