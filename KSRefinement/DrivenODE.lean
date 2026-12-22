import KSRefinement.WilsonODE

/-!
# A finite-time ODE with continuous parameters

The cutoff is made in the joint space of inputs and unknowns. Its
support provides uniform speed and Lipschitz constants on an entire
time interval, without any regularity estimate on the input path.
-/
noncomputable section
namespace KS.GlobalODE
open Set
open scoped NNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

theorem cutoff [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ ∀ x ∈ s, χ x = 1 := by
  let G := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : E ≃L[ℝ] G := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn L.continuous.continuousOn
  let χ : ContDiffBump (0 : G) := ⟨|C|+1, |C|+2,by positivity,by linarith⟩
  refine ⟨(χ : G → ℝ) ∘ L,(show ContDiff ℝ 1 (χ : G → ℝ) from χ.contDiff).comp L.contDiff,
    χ.hasCompactSupport.comp_homeomorph L.toHomeomorph,fun x hx => ?_⟩
  apply χ.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hC x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem driven [CompleteSpace E] {v : F × E → E} (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport v) {p : ℝ → F} (hp : ContinuousOn p (Icc a b))
    (hab : a ≤ b) (x : E) :
    ∃ u : ℝ → E, u a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (v (p t,u t)) (Icc a b) t := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hv one_ne_zero
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hv.continuous
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have h : IsPicardLindelof (fun t y => v (p t,y)) (⟨a,le_rfl,hab⟩ : Icc a b) x
      ⟨C * (b-a), mul_nonneg hC₀ (sub_nonneg.mpr hab)⟩ 0 ⟨C,hC₀⟩ K := by
    refine ⟨?_,?_, fun _ _ _ _ => hC _, ?_⟩
    · intro t _
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro y z
      simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg (x := y) (y := z))] using
        hK.dist_le_mul (p t,y) (p t,z)
    · intro y _
      exact hv.continuous.comp_continuousOn (hp.prodMk continuousOn_const)
    change C * max (b-a) (a-a) ≤ C * (b-a) - ↑(0 : NNReal)
    simp [sub_nonneg.mpr hab]
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

end KS.GlobalODE
