import KSRefinement.RootTaylor

/-!
# Derivatives of the radial Taylor expansion

Only local smoothness at the point on the ray is used. In particular,
the derivatives within the closed segment at its endpoints have the
same normalization as the Fréchet tensors on the field space.
-/
noncomputable section
namespace KS.Trial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ}

theorem pullback_at (L : G →L[ℝ] E) {f : E → F} {y : G}
    (hf : ContDiffAt ℝ n f (L y)) :
    iteratedFDeriv ℝ n (f ∘ L) y =
      (iteratedFDeriv ℝ n f (L y)).compContinuousLinearMap fun _ => L := by
  obtain ⟨s,hs,hd⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨u,hu,ho,hy⟩ := mem_nhds_iff.mp hs
  have hp := ho.preimage L.continuous
  have hy' : y ∈ L ⁻¹' u := hy
  rw [← iteratedFDerivWithin_of_isOpen n hp hy',← iteratedFDerivWithin_of_isOpen n ho hy]
  exact L.iteratedFDerivWithin_comp_right (hd.mono hu) ho.uniqueDiffOn hp.uniqueDiffOn hy le_rfl

theorem radial_derivative {f : E → ℝ} (x : E) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hf : ContDiffAt ℝ n f (u • x)) :
    iteratedDerivWithin n (fun t : ℝ => f (t • x)) (Set.Icc 0 1) u =
      iteratedFDeriv ℝ n f (u • x) (fun _ => x) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  change iteratedDerivWithin n (f ∘ L) _ u = _
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedFDerivWithin_eq_iteratedFDeriv
    (uniqueDiffOn_Icc zero_lt_one) (hf.comp u L.contDiff.contDiffAt) hu,pullback_at L hf]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,L]

theorem radial_coefficient {f : E → ℝ} (x : E) (hf : ContDiffAt ℝ n f 0) :
    segmentJet (fun t : ℝ => f (t • x)) n =
      (n.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ n f 0 (fun _ => x) := by
  rw [segmentJet,radial_derivative x (Set.left_mem_Icc.mpr zero_le_one) (by simpa using hf),zero_smul]

end KS.Trial
