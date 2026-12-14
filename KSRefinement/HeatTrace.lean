import KSRefinement.Thermal
import KSRefinement.Projection

/-!
# The remaining spectral inputs

Closing a cycle of gauge-projected transfer kernels should give the diagonal
of the physical heat kernel. A second input expands this diagonal in energy
eigenstates. Both statements are independent of the choice of Wilson loops.
We deduce the required equality of measures, including temporal Haar
integration, and specialize the physical rate to a normalized spectral sum.
-/

noncomputable section
namespace KS
open Wilson MeasureTheory Real Filter Topology
open scoped ENNReal

variable {N T : ℕ} [NeZero N] [NeZero T] {β : ℝ}

/-- The first input is the cyclic composition formula, tested on measurable sets.
The second is an almost everywhere spectral expansion of the resulting diagonal. -/
structure HeatDiagonal (S : SpectralData N) (β : ℝ) (W : SlabLaw N T) where
  density : Config N → ℝ
  close : ∀ s : Set (Config N), MeasurableSet s →
    (spatialHaar N).withDensity (fun U => ENNReal.ofReal (density U)) s =
      ENNReal.ofReal (∫ U, (s.indicator (fun _ => (1:ℝ))) (U 0) *
        ∏ j : ZMod T, Projection.projectedKernel W.kernel (U j) (U (j+1))
          ∂Projection.spatialHaar N T)
  expansion : ∀ᵐ U ∂spatialHaar N,
    HasSum (fun i => S.weight β i * ‖S.ψ i U‖ ^ 2) (density U)

variable {S : SpectralData N} {W : SlabLaw N T}

theorem HeatDiagonal.spectral_measure (D : HeatDiagonal S β W) :
    (spatialHaar N).withDensity (fun U => ENNReal.ofReal (D.density U)) =
      Measure.sum (S.component β) := by
  let f : ℕ → Config N → ℝ≥0∞ := fun i U =>
    ENNReal.ofReal (S.weight β i) * ENNReal.ofReal (‖S.ψ i U‖ ^ 2)
  have hm (i : ℕ) : Measurable (f i) :=
    measurable_const.mul ((S.measurable i).norm.pow_const 2).ennreal_ofReal
  have he : (fun U => ENNReal.ofReal (D.density U)) =ᵐ[spatialHaar N] ∑' i, f i := by
    filter_upwards [D.expansion] with U h
    simp only [← h.tsum_eq, tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)]
    have hn (i : ℕ) : 0 ≤ S.weight β i := (exp_pos _).le
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hn i) (sq_nonneg _)) h.summable]
    exact tsum_congr fun i => ENNReal.ofReal_mul (hn i)
  rw [withDensity_congr_ae he, withDensity_tsum hm]
  apply congrArg Measure.sum
  funext i
  exact withDensity_smul _ ((S.measurable i).norm.pow_const 2).ennreal_ofReal

theorem HeatDiagonal.diagonal (D : HeatDiagonal S β W) : S.Diagonal β W := by
  letI : IsFiniteMeasure (unnormalized T W.kernel) :=
    ⟨by rw [unnormalized_mass]; exact slabPartition_lt_top _ _ W.continuous⟩
  rw [SpectralData.Diagonal, ← D.spectral_measure]
  ext1 s hs
  let F : Config N → ℝ := s.indicator (fun _ => 1)
  have hf : Measurable F := measurable_const.indicator hs
  have hb : ∀ U, |F U| ≤ 1 := by
    intro U
    by_cases h : U ∈ s <;> simp [F, h]
  have ht := Projection.integral_with_slice T W.kernel W.continuous F hf hb
  rw [D.close s hs, ← ht, ← ofReal_measureReal (measure_ne_top _ s)]
  congr 1
  rw [← integral_indicator_one hs]
  change (∫ U, F U ∂(unnormalized T W.kernel).map slice) = _
  rw [integral_map (measurable_slice N T).aemeasurable
    hf.aestronglyMeasurable]
  rw [unnormalized, integral_withDensity_eq_integral_toReal_smul
    (continuous_slabWeight W.kernel W.continuous).measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (slabWeight_pos W.kernel W.positive x).le, smul_eq_mul, mul_comm]

/-- (P) for a fixed temperature and an explicit normalized Gibbs series.
No comparison bound on these series occurs among the hypotheses. -/
theorem spectral_P (D : Lattice N T) (γ : List Rectangle) (L : ℝ) (hL : 0 < L)
    (hgrid : L / D.a₀ = (N : ℝ)) (S : ∀ j : ℕ, SpectralData (N * 2^j))
    (heat : ∀ n, HeatDiagonal (S n) β (D.laws n)) (E : Estimates (D.family γ) N) :
    let R := thermal D β S γ
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ CauchySeq R ∧
      ∃ v : ℝ, Tendsto R atTop (𝓝 v) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let a := D.a₀ / 2 ^ n
        (∀ m ≥ n, |R n - R m| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ))) ∧
        |R n - v| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ)) := by
  obtain ⟨C, h⟩ := thermal_convergence D γ S (fun n => (heat n).diagonal) E
  exact ⟨C, E.P.c, h.C_pos, h.c_pos, h.cauchy, h.physical hL D.positive hgrid⟩

end KS
