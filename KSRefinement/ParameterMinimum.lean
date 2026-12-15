import KSRefinement.ParameterGradient

/-!
# Uniform differentiation of the selected stationary point

The uniqueness radius and the controlled inverse are supplied by the
fixed-background theorem. The remaining analytic input is a bound on
the joint derivatives in the parameter and the slice coordinate.
-/
noncomputable section
namespace KS.Smooth
open Flat Decay Filter Topology
open scoped Matrix
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [DecidableEq I]
  {n : ℕ} {A B C D a b K η V : ℝ} {x : E} {y : I → ℝ} {f : E → I → ℝ}
  {P : E × (I → ℝ) → ℝ}

omit [NormedSpace ℝ E] in
theorem selected_minimum (hm : ∀ᶠ z in 𝓝 x,
    InteriorMinimum (fun v => P (z,v)) a b K (f z)) :
    Selected (verticalGrad P) f x := by
  right
  have h0 : ‖f x‖ < 2*a := by
    have h := hm.self_of_nhds.interior
    linarith [norm_nonneg (f x)]
  have h₁ : ∀ᶠ z : E × (I → ℝ) in 𝓝 (x,f x), ‖z.2‖ < 2*a :=
    continuousAt_snd.norm.eventually (gt_mem_nhds h0)
  filter_upwards [h₁,continuousAt_fst.eventually hm] with z hz h
  exact fun he => (h.unique z.2 hz.le he).symm

variable [CompleteSpace E] [PseudoMetricSpace I]

theorem minimum_bound (hp : AtBound (n+2) P (x,f x) A)
    (hm : ∀ᶠ z in 𝓝 x, InteriorMinimum (fun v => P (z,v)) a b K (f z))
    (hi : Decay.Controlled η V b (hessian (fun v => P (x,v)) (f x)))
    (hη : 0 ≤ η) (hv : 0 < V) (hb : 0 < b) (hx : ‖x‖ ≤ B) :
    AtBound (n+1) f x (implicitCost A (max B a) (V / (b/2)) (n+1)) := by
  let H := hessian (fun v => P (x,v)) (f x)
  let T : (I → ℝ) →L[ℝ] (I → ℝ) := (Matrix.toLin' H⁻¹).toContinuousLinearMap
  obtain ⟨h₁,h₂,h₃⟩ := hi.at_zero
  have he : ∀ᶠ y in 𝓝 x, verticalGrad P (y,f y) = 0 :=
    hm.mono (fun _ h => h.stationary)
  refine selected_bound (T := T) (vertical_bound hp) he (selected_minimum hm) ?_ ?_ ?_
    (hx.trans (le_max_left ..)) (hm.self_of_nhds.interior.le.trans (le_max_right ..))
  · intro v
    rw [alongGraph,vertical_hessian hp]
    change H⁻¹ *ᵥ H *ᵥ v = v
    rw [Matrix.mulVec_mulVec,h₂,Matrix.one_mulVec]
  · intro w
    rw [alongGraph,vertical_hessian hp]
    change H *ᵥ H⁻¹ *ᵥ w = w
    rw [Matrix.mulVec_mulVec,h₁,Matrix.one_mulVec]
  exact T.opNorm_le_bound (by positivity) (h₃.sup_bound hη (by positivity))

end KS.Smooth
