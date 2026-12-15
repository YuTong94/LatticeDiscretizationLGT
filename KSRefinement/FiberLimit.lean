import KSRefinement.FiberContent

/-!
# Monotone passage to the sharp open event

Only the moving-center formula for continuous weights is used.
At fixed output the same approximating sequence increases inside
the explicit fiber integral.
-/
noncomputable section
namespace KS.Cube
open Wilson MeasureTheory Set Metric Decay Filter Topology
open scoped ENNReal NNReal Matrix

variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [PseudoMetricSpace Z] {p : I × Fin 3 → Z}
  {L : Matrix (J × Fin 3) (I × Fin 3) ℝ}
  {f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ} {V W : (I → SU2) → ℝ}
  {r d η : ℝ} {H : Set (I → SU2)} {A : I → SU2}

theorem fiberWeight_mono (h : LevelChart p L (normal L) f r η)
    (hd : LinkBox d) (hr : d ≤ r) (A : I → SU2) (t : ℝ≥0) (hv : V ≤ W)
    {y : I × Fin 3 → ℝ} (hy : y ∈ fiberBox L f d) :
    fiberWeight A L f r d t V y ≤ fiberWeight A L f r d t W y :=
  mul_le_mul_left' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hv _) (hd.array_pos (fiberBox_inside h hr hy)).le)
    (innerCut_nonneg ..))) _

theorem fiberContent_mono (h : LevelChart p L (normal L) f r η)
    (hd : LinkBox d) (hr : d ≤ r) (A : I → SU2) (t : ℝ≥0) (hv : V ≤ W) :
    fiberContent A L f r d t V ≤ fiberContent A L f r d t W :=
  mul_le_mul_left' (setLIntegral_mono' (fiberBox_measurable h hr)
    fun _ hy => fiberWeight_mono h hd hr A t hv hy) _

theorem fiberContent_limit (h : LevelChart p L (normal L) f r η)
    (hd : LinkBox d) (hr : d ≤ r) (A : I → SU2) (t : ℝ≥0)
    {U : ℕ → (I → SU2) → ℝ} (hu : OpenApprox H V U) :
    Tendsto (fun n => fiberContent A L f r d t (U n)) atTop
      (𝓝 (fiberContent A L f r d t (H.indicator V))) := by
  have hm := fiberBox_measurable h hr
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (μ := volume.restrict (fiberBox L f d))
    (f := fun n => fiberWeight A L f r d t (U n))
    (F := fiberWeight A L f r d t (H.indicator V))
    (fun n => (fiberWeight_continuous h hr t A (hu.regular n)).aemeasurable hm)
    (ae_restrict_of_forall_mem hm fun _ hy => fun _ _ hle =>
      fiberWeight_mono h hd hr A t (fun u => hu.mono u hle) hy)
    (ae_of_all _ fun y => tendsto_nhds_of_eventually_eq (by
      filter_upwards [hu.exact (linksAt A (levelMap L (normal L) f r y))] with n hn
      simp only [fiberWeight,inputTest,hn]))
  exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp hlim

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem pushLaw_limit {Q : (I → SU2) → J → SU2} (hq : Measurable Q)
    {E : Set (J → SU2)} (hm : MeasurableSet E)
    {U : ℕ → (I → SU2) → ℝ} (hu : OpenApprox H V U) :
    Tendsto (fun n => pushLaw Q (U n) E) atTop (𝓝 (pushLaw Q (H.indicator V) E)) := by
  simp only [pushLaw,Measure.map_apply hq hm,withDensity_apply _ (hq hm)]
  apply lintegral_tendsto_of_tendsto_of_monotone
  · exact fun n => (hu.regular n).measurable.ennreal_ofReal.aemeasurable
  · exact ae_of_all _ fun x => fun _ _ hle => ENNReal.ofReal_le_ofReal (hu.mono x hle)
  exact ae_of_all _ fun x => tendsto_nhds_of_eventually_eq
    ((hu.exact x).mono fun _ he => congrArg ENNReal.ofReal he)

end KS.Cube
