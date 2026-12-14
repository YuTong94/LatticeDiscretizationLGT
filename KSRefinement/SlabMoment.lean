import KSRefinement.SlabEnergy
import KSRefinement.TileMoment

/-!
# Uniform exponential moment for the exact microscopic law

The spacetime dimensions N and T are unrestricted. The spatial and
temporal spacings are L/N and τ/N respectively.
-/

noncomputable section
namespace KS.Micro
open Wilson Energy Grid Real MeasureTheory Hamiltonian

variable {N T : ℕ} [NeZero N] [NeZero T] {G τ L : ℝ}

theorem slab_average (K : SlabKernel N) (hc : Continuous (Function.uncurry K))
    (hp : ∀ U V, 0 < K U V) (F : SpaceTime N T → ℝ) :
    (∫ U, F U ∂slabMeasure T K) =
      (∫ U, F U * slabWeight K U ∂productHaar N T) / (slabPartition T K).toReal := by
  have hn : ∀ᵐ U ∂productHaar N T, slabDensity K U < ⊤ := by
    refine ae_of_all _ fun U => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact ENNReal.inv_lt_top.mpr (slabPartition_pos T K hc hp)
  rw [slabMeasure,integral_withDensity_eq_integral_toReal_smul (measurable_slabDensity K hc) hn,
    div_eq_mul_inv,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [slabDensity,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (slabWeight_pos K hp U).le,smul_eq_mul]
  ring

theorem weighted_expectation {D D' r : ℝ} {K : SlabKernel N}
    (hc : Continuous (Function.uncurry K)) (hp : ∀ U V, 0 < K U V)
    (hs : ∀ U V, exp (r * (energy U + shiftCost U V)) * K U V ≤ exp (fee D N))
    (hl : exp (-(T * fee D' N)) ≤ (slabPartition T K).toReal) :
    (∫ U, exp (r * W U) ∂slabMeasure T K) ≤ exp (T * fee (D+D') N) := by
  letI : BorelSpace (SpaceTime N T) := Trial.borel _ _
  have hi : Integrable (fun U => exp (r * W U) * slabWeight K U) (productHaar N T) :=
    (((continuous_const.mul Tile.Layout.continuous_W).rexp).mul
      (continuous_slabWeight K hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hi (integrable_const _) (weighted_slab hp hs)
  rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
  rw [slab_average _ hc hp,div_le_iff₀ ((exp_pos _).trans_le hl)]
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le))
  rw [← exp_add,fee_add,mul_add,add_neg_cancel_right]

theorem slab_moment (hg : 0 < G) (hl : 0 < L) (ht : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N T : ℕ) [NeZero N] [NeZero T] (K : Heat N G (L/N)),
      (∫ U, exp (rate G L τ * N * W U) ∂slabMeasure T (K.kernel (τ/N))) ≤
        exp (T * fee D N) := by
  obtain ⟨D,hD,h⟩ := kernel_bound hg hl ht
  obtain ⟨D',hD',h'⟩ := partition_bound hg hl ht
  refine ⟨D+D',add_pos hD hD',fun N T _ _ K => ?_⟩
  have hp := div_pos ht (Nat.cast_pos.mpr (NeZero.pos N) : (0:ℝ) < N)
  exact weighted_expectation (K.continuous _ hp) (K.positive _ hp) (h N K) (h' N T K)

end KS.Micro
