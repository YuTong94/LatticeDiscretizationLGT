import KSRefinement.LevelChart

/-!
# Smooth inverse of the rectified constraint

The inverse function theorem applies at every interior point. On a
neighborhood of the image, its local inverse agrees with the inverse
selected by the closed ball. This also gives the derivative on the
level set after composition with the fixed kernel projection.
-/
noncomputable section
namespace KS.Decay
open Filter Topology Metric
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [DecidableEq X]

theorem smooth_selected_inverse {g u : (X → ℝ) → X → ℝ} {z : X → ℝ}
    {A B : Matrix X X ℝ} (ha : A*B = 1) (hb : B*A = 1)
    (hc : ∀ n : ℕ, ContDiffAt ℝ n g z)
    (hd : HasFDerivAt g (Matrix.toLin' A).toContinuousLinearMap z)
    (hu : ∀ᶠ x in 𝓝 z, u (g x) = x) :
    HasFDerivAt u (Matrix.toLin' B).toContinuousLinearMap (g z) ∧
    ∀ n : ℕ, ContDiffAt ℝ n u (g z) := by
  let E : (X → ℝ) ≃L[ℝ] (X → ℝ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap (Matrix.toLin' A).toContinuousLinearMap
      (Matrix.toLin' B).toContinuousLinearMap
      (by ext1 v; change A *ᵥ B *ᵥ v = v; rw [Matrix.mulVec_mulVec,ha,Matrix.one_mulVec])
      (by ext1 v; change B *ᵥ A *ᵥ v = v; rw [Matrix.mulVec_mulVec,hb,Matrix.one_mulVec])
  have hd' : HasFDerivAt g (E : (X → ℝ) →L[ℝ] (X → ℝ)) z := hd
  have hf (n : ℕ) : HasFDerivAt u (Matrix.toLin' B).toContinuousLinearMap (g z) ∧
      ContDiffAt ℝ n u (g z) := by
    have hn : (↑(n+1) : WithTop ℕ∞) ≠ 0 := by simp
    have he := (hc (n+1)).hasStrictFDerivAt hd' hn
    let v := he.localInverse g E z
    have ht : Tendsto v (𝓝 (g z)) (𝓝 z) := by
      have hh := he.to_localInverse.continuousAt.tendsto
      rwa [he.localInverse_apply_image] at hh
    have hv : u =ᶠ[𝓝 (g z)] v := by
      filter_upwards [he.eventually_right_inverse, ht.eventually hu] with a h1 h2
      change u (g (v a)) = v a at h2
      rw [show g (v a) = a from h1] at h2
      exact h2
    exact ⟨he.to_localInverse.hasFDerivAt.congr_of_eventuallyEq hv,
      (((hc (n+1)).to_localInverse hd' hn).of_le (by simp)).congr_of_eventuallyEq hv⟩
  exact ⟨(hf 0).1,fun n => (hf n).2⟩

variable [Fintype Y] [DecidableEq Y] [PseudoMetricSpace Z]
  {p : X → Z} {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}
  {f : (X → ℝ) → Y → ℝ} {y z : X → ℝ} {r η : ℝ}

def levelMatrix (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (f : (X → ℝ) → Y → ℝ)
    (z : X → ℝ) := (1 + liftMatrix L R f z)⁻¹ * (1 - R * L)

namespace LevelChart
variable (h : LevelChart p L R f r η)
include h

theorem smooth_forward (hz : ‖z‖ ≤ r) (n : ℕ) :
    ContDiffAt ℝ n (rectify L R f) z := by
  have hl : ContDiffAt ℝ n L.mulVec z :=
    (Matrix.toLin' L).toContinuousLinearMap.contDiff.contDiffAt
  have hr : ContDiff ℝ n R.mulVec := (Matrix.toLin' R).toContinuousLinearMap.contDiff
  exact contDiffAt_id.add (hr.contDiffAt.comp z ((h.smooth z hz n).sub hl))

theorem smooth_inverse (hz : ‖z‖ < r) :
    HasFDerivAt (unrectify L R f r)
      (Matrix.toLin' (1 + liftMatrix L R f z)⁻¹).toContinuousLinearMap (rectify L R f z) ∧
    ∀ n : ℕ, ContDiffAt ℝ n (unrectify L R f r) (rectify L R f z) := by
  obtain ⟨ha,hb,_⟩ := h.inverse hz.le
  apply smooth_selected_inverse ha hb (h.smooth_forward hz.le) (rectify_derivative L R (h.diff hz.le))
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with x hx
  exact h.undo (le_of_lt hx)

theorem level_smooth (hs : ‖(1-R*L) *ᵥ y‖ + ‖R *ᵥ f 0‖ < r/2) :
    HasFDerivAt (levelMap L R f r)
      (Matrix.toLin' (levelMatrix L R f (levelMap L R f r y))).toContinuousLinearMap y ∧
    ∀ n : ℕ, ContDiffAt ℝ n (levelMap L R f r) y := by
  have hi := h.smooth_inverse (h.solve hs).1
  rw [h.forward hs] at hi
  let K := (Matrix.toLin' (1-R*L)).toContinuousLinearMap
  refine ⟨?_,fun n => (hi.2 n).comp y K.contDiff.contDiffAt⟩
  have he := hi.1.comp y K.hasFDerivAt
  rw [levelMatrix,Matrix.toLin'_apply',Matrix.mulVecLin_mul]
  exact he

end LevelChart
end KS.Decay
