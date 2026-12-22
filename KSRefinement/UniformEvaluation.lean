import KSRefinement.PhysicalSector

/-!
# Uniform estimates for polynomial representatives

For any two configurations, translation carries evaluation at one to
evaluation at the other while preserving the polynomial degree and L² norm.
Averaging the finite-dimensional Cauchy–Schwarz inequality thus bounds
every point evaluation by the square root of the dimension.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory Module
open scoped InnerProductSpace

variable {N d : ℕ} [NeZero N]

theorem room_rank (N d : ℕ) [NeZero N] :
    finrank ℂ (room N d) ≤ (1+d)^Fintype.card (Index N) := by
  let i : room N d →ₗ[ℂ] F N d :=
    ⟨⟨fun p => ⟨p.val.val,p.property⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hi : Function.Injective i := fun _ _ he =>
    Subtype.ext (Subtype.ext (show _ = _ from congrArg (fun z : F N d => z.val) he))
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans (F_rank _ _)

private theorem move (p : core N) (hp : p.val ∈ F N d) (U V : Config N) :
    ∃ q : room N d, ‖q‖ = ‖p‖ ∧ rep q.val V = rep p U := by
  let L := U * V⁻¹
  have hm := rotate_mem (rep_cut.mpr hp) L 1
  let q := make hm
  have hq : (rep q : Wave N) = rep p ∘ rotate L 1 := rep_make hm
  refine ⟨⟨q,rep_cut.mp (hq.symm ▸ hm)⟩,?_,?_⟩
  · change ‖q.val‖ = ‖p.val‖
    rw [← pull_rep L 1 hq,LinearIsometry.norm_map]
  · change rep q V = _
    rw [hq,Function.comp_apply,rotate,mul_one,show L * V = U from inv_mul_cancel_right _ _]

private theorem evaluate {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ (room N d))
    (q : room N d) (V : Config N) :
    ‖rep q.val V‖^2 ≤ ‖q‖^2 * ∑ i, ‖rep (b i).val V‖^2 := by
  let L := (repL N).comp (room N d).subtype
  have he := congrArg L (b.sum_repr q)
  simp only [map_sum,map_smul,b.repr_apply_apply] at he
  have hv := congrFun he V
  rw [Finset.sum_apply] at hv
  change ∑ i, ⟪b i,q⟫_ℂ * rep (b i).val V = rep q.val V at hv
  rw [← hv]
  have h := norm_sum_le Finset.univ (fun i => ⟪b i,q⟫_ℂ * rep (b i).val V)
  simp only [norm_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖⟪b i,q⟫_ℂ‖) (fun i => ‖rep (b i).val V‖)
  rw [b.sum_sq_norm_inner_right] at hh
  exact hh

private theorem average {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m : ℕ} {a b : ℝ} {g : Fin m → X → ℝ}
    (hi : ∀ i, Integrable (g i) μ) (hn : ∀ i, (∫ V, g i V ∂μ) = 1)
    (h : (fun _ : X => a) ≤ fun V => b * ∑ i, g i V) :
    a ≤ b * (m:ℝ) := by
  have h' := integral_mono (integrable_const _)
    ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul _) h
  rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul,
    integral_finsetSum _ (fun i _ => hi i)] at h'
  simpa only [hn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] using h'

theorem eval_sq (p : core N) (hp : p.val ∈ F N d) (U : Config N) :
    ‖rep p U‖^2 ≤ ‖p‖^2 * (finrank ℂ (room N d) : ℝ) := by
  let b := stdOrthonormalBasis ℂ (room N d)
  let g := fun i V => ‖rep (b i).val V‖^2
  have hi (i) : Integrable (g i) (spatialHaar N) :=
    ((rep (b i).val).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn (i) : (∫ V, g i V ∂spatialHaar N) = 1 := by
    unfold g
    rw [← lift_sq,lift_rep]
    change ‖b i‖^2 = _
    rw [b.orthonormal.norm_eq_one,one_pow]
  have h : (fun _ : Config N => ‖rep p U‖^2) ≤
      fun V => ‖p‖^2 * ∑ i, g i V := by
    intro V
    obtain ⟨q,hq,hv⟩ := move p hp U V
    exact (congrArg (fun z : ℂ => ‖z‖^2) hv.symm).le.trans
      ((evaluate b q V).trans_eq (congrArg (fun r : ℝ => r^2 * ∑ i, g i V) hq))
  exact average hi hn h

abbrev degrees (N : ℕ) [NeZero N] := Fintype.card (Index N)

theorem uniform (p : core N) (hp : p.val ∈ F N d) :
    ‖rep p‖ ≤ (1+(d:ℝ))^degrees N * ‖p‖ := by
  have hm : 1 ≤ (1+(d:ℝ))^degrees N := one_le_pow₀ (by simp)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro U
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_comm]
  refine (eval_sq p hp U).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have h : (finrank ℂ (room N d) : ℝ) ≤ (1+(d:ℝ))^degrees N := by
    exact_mod_cast room_rank N d
  exact h.trans (by nlinarith)

end KS.Hamiltonian.Poly
