import KSRefinement.Euclidean
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrating the temporal gauge links

For each fixed sequence of spatial configurations, the integration over
temporal links factors into one Haar average per kernel. The resulting
kernel is invariant under a gauge change at its upper endpoint. Inserting
a bounded measurable observable on slice zero gives the same product formula
for the unnormalized integral.
-/

noncomputable section

namespace KS.Projection

open Wilson MeasureTheory
open scoped ENNReal

def vertexHaar (N : ℕ) [NeZero N] : Measure (Gauge N) :=
  Measure.pi fun _ : Vertex N => linkHaar

def configHaar (N : ℕ) [NeZero N] : Measure (Config N) :=
  Measure.pi fun _ : Vertex N => Measure.pi fun _ : Fin 2 => linkHaar

def spatialHaar (N T : ℕ) [NeZero N] [NeZero T] : Measure (ZMod T → Config N) :=
  Measure.pi fun _ : ZMod T => configHaar N

def temporalHaar (N T : ℕ) [NeZero N] [NeZero T] : Measure (ZMod T → Gauge N) :=
  Measure.pi fun _ : ZMod T => vertexHaar N

instance vertex_probability (N : ℕ) [NeZero N] : IsProbabilityMeasure (vertexHaar N) :=
  Measure.pi.instIsProbabilityMeasure fun _ : Vertex N => linkHaar

instance config_probability (N : ℕ) [NeZero N] : IsProbabilityMeasure (configHaar N) := by
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => linkHaar) :=
    Measure.pi.instIsProbabilityMeasure _
  exact Measure.pi.instIsProbabilityMeasure (fun _ : Vertex N => Measure.pi fun _ : Fin 2 => linkHaar)

instance spatial_probability (N T : ℕ) [NeZero N] [NeZero T] :
    IsProbabilityMeasure (spatialHaar N T) :=
  Measure.pi.instIsProbabilityMeasure fun _ : ZMod T => configHaar N

instance temporal_probability (N T : ℕ) [NeZero N] [NeZero T] :
    IsProbabilityMeasure (temporalHaar N T) :=
  Measure.pi.instIsProbabilityMeasure fun _ : ZMod T => vertexHaar N

theorem productHaar_eq (N T : ℕ) [NeZero N] [NeZero T] :
    productHaar N T = (spatialHaar N T).prod (temporalHaar N T) := rfl

variable {N T : ℕ} [NeZero N] [NeZero T]

/-- Averaging the upper endpoint implements the gauge projection. -/
def projectedKernel (K : SlabKernel N) : SlabKernel N :=
  fun U V => ∫ g, K U (gauge g V) ∂vertexHaar N

/-- Each temporal gauge variable occurs in a single slab. -/
theorem temporal_integral (K : SlabKernel N) (U : ZMod T → Config N) :
    (∫ v, slabWeight K (U, v) ∂temporalHaar N T) =
      ∏ j : ZMod T, projectedKernel K (U j) (U (j + 1)) := by
  letI : MeasureSpace (Gauge N) := MeasureSpace.mk (vertexHaar N)
  haveI : SigmaFinite (volume : Measure (Gauge N)) := by
    change SigmaFinite (vertexHaar N)
    infer_instance
  exact integral_fintype_prod_eq_prod (ZMod T) (E := fun _ => Gauge N)
    (fun j g => K (U j) (gauge g (U (j + 1))))

instance vertex_left (N : ℕ) [NeZero N] : Measure.IsMulLeftInvariant (vertexHaar N) := by
  unfold vertexHaar
  infer_instance

/-- A right translate of probability Haar is another left-invariant probability measure. -/
instance vertex_right (N : ℕ) [NeZero N] : Measure.IsMulRightInvariant (vertexHaar N) := by
  constructor
  intro g
  let C : TopologicalSpace.PositiveCompacts (Gauge N) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := (vertexHaar N).map (fun h => h * g)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  haveI : Measure.IsMulLeftInvariant μ := by unfold μ; infer_instance
  have e₁ : μ = Measure.haarMeasure C := ((Measure.haarMeasure_eq_iff C μ).mpr measure_univ).symm
  have e₂ : vertexHaar N = Measure.haarMeasure C :=
    ((Measure.haarMeasure_eq_iff C (vertexHaar N)).mpr measure_univ).symm
  exact e₁.trans e₂.symm

omit [NeZero N] in
private theorem gauge_comp (g h : Gauge N) (U : Config N) :
    gauge g (gauge h U) = gauge (g * h) U := by
  funext x i
  simp [Wilson.gauge, mul_assoc]

theorem projectedKernel_gauge (K : SlabKernel N) (U V : Config N) (h : Gauge N) :
    projectedKernel K U (gauge h V) = projectedKernel K U V := by
  simp only [projectedKernel, gauge_comp]
  exact integral_mul_right_eq_self (fun g => K U (gauge g V)) h

/-- If the original kernel is invariant under simultaneous transformations,
the averaged kernel is invariant separately at both endpoints. -/
theorem projectedKernel_invariant (K : SlabKernel N)
    (hK : ∀ (g : Gauge N) (U V : Config N), K (gauge g U) (gauge g V) = K U V)
    (g h : Gauge N) (U V : Config N) :
    projectedKernel K (gauge g U) (gauge h V) = projectedKernel K U V := by
  rw [projectedKernel_gauge]
  have eq := integral_mul_left_eq_self (μ := vertexHaar N)
    (fun p => K (gauge g U) (gauge p V)) g
  simp only [← gauge_comp, hK] at eq
  exact eq.symm

theorem projectedKernel_idem (K : SlabKernel N) :
    projectedKernel (projectedKernel K) = projectedKernel K := by
  funext U V
  change (∫ g, projectedKernel K U (gauge g V) ∂vertexHaar N) = projectedKernel K U V
  simp [projectedKernel_gauge]

/-- Fubini with any measurable slice observable bounded by one. -/
theorem integral_with_slice (T : ℕ) [NeZero T] (K : SlabKernel N)
    (hc : Continuous (Function.uncurry K)) (F : Config N → ℝ)
    (hF : Measurable F) (hb : ∀ U, |F U| ≤ 1) :
    (∫ x, F (slice x) * slabWeight K x ∂productHaar N T) =
      ∫ U, F (U 0) * ∏ j : ZMod T, projectedKernel K (U j) (U (j + 1)) ∂spatialHaar N T := by
  have hw : Integrable (slabWeight K) (productHaar N T) :=
    (continuous_slabWeight K hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun x => F (slice x) * slabWeight K x) (productHaar N T) :=
    hw.bdd_mul (hF.comp (measurable_slice N T)).aestronglyMeasurable
      ⟨1, fun x => by simpa only [Real.norm_eq_abs] using hb (slice x)⟩
  rw [productHaar_eq] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (∫ v, F (U 0) * slabWeight K (U, v) ∂temporalHaar N T) = _
  rw [integral_const_mul, temporal_integral]

/-- The denominator is the same cyclic product, integrated without an insertion. -/
theorem partition_real (d : SlabLaw N T) :
    (slabPartition T d.kernel).toReal =
      ∫ U, ∏ j : ZMod T, projectedKernel d.kernel (U j) (U (j + 1)) ∂spatialHaar N T := by
  have hw : Integrable (slabWeight d.kernel) (productHaar N T) :=
    (continuous_slabWeight d.kernel d.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp : ∀ x : SpaceTime N T, 0 ≤ slabWeight d.kernel x :=
    fun x => (slabWeight_pos d.kernel d.positive x).le
  have h := integral_with_slice T d.kernel d.continuous (fun _ => 1) measurable_const
    (fun _ => by simp)
  simp only [one_mul] at h
  unfold slabPartition
  rw [← ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ hp),
    ENNReal.toReal_ofReal (integral_nonneg hp)]
  exact h

theorem projected_partition_pos (d : SlabLaw N T) :
    0 < ∫ U, ∏ j : ZMod T, projectedKernel d.kernel (U j) (U (j + 1)) ∂spatialHaar N T := by
  rw [← partition_real d]
  exact ENNReal.toReal_pos (slabPartition_pos T d.kernel d.continuous d.positive).ne'
    (slabPartition_lt_top T d.kernel d.continuous).ne

/-- The normalized expectation is a ratio of spatial integrals of projected kernels. -/
theorem slice_expectation (d : SlabLaw N T) (F : Config N → ℝ)
    (hF : Measurable F) (hb : ∀ U, |F U| ≤ 1) :
    (∫ x, F (slice x) ∂d.μ) =
    (∫ U, F (U 0) * ∏ j : ZMod T, projectedKernel d.kernel (U j) (U (j + 1)) ∂spatialHaar N T) /
    (∫ U, ∏ j : ZMod T, projectedKernel d.kernel (U j) (U (j + 1)) ∂spatialHaar N T) := by
  have hn : ∀ᵐ x ∂productHaar N T, slabDensity d.kernel x < ⊤ := by
    refine ae_of_all _ fun x => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact ENNReal.inv_lt_top.mpr (slabPartition_pos T d.kernel d.continuous d.positive)
  rw [d.density, slabMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_slabDensity d.kernel d.continuous) hn,
    ← integral_with_slice T d.kernel d.continuous F hF hb, ← partition_real d,
    div_eq_mul_inv, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [slabDensity, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (slabWeight_pos d.kernel d.positive x).le, smul_eq_mul]
  ring

/-- Specialize to any list of flowed Wilson loops on the initial slice. -/
theorem wilson_expectation (d : SlabLaw N T) (Φ : Wilson.Flow N)
    (hΦ : ∀ s, Measurable (Φ s)) (loops : List (Loop N)) :
    (∫ x, observable Φ loops (slice x) ∂d.μ) =
    (∫ U, observable Φ loops (U 0) * ∏ j : ZMod T, projectedKernel d.kernel (U j) (U (j + 1))
      ∂spatialHaar N T) /
    (∫ U, ∏ j : ZMod T, projectedKernel d.kernel (U j) (U (j + 1)) ∂spatialHaar N T) :=
  slice_expectation d _ (measurable_observable Φ hΦ loops) (abs_observable_le_one Φ loops)

end KS.Projection
