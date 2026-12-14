import KSRefinement.Wilson
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The finite Euclidean slab law

A spacetime field consists of periodic spatial slices and one temporal transporter
at every vertex of each slice. The upper endpoint of each kernel is moved into
the lower endpoint's gauge frame. The normalized positive kernel product defines
a probability measure against the product of normalized Haar measures.

The construction takes a continuous strictly positive kernel as input. Identifying
a particular kernel with the Kogut–Susskind semigroup and proving the thermal
trace representation are separate analytic questions.
-/

noncomputable section

namespace KS

open Wilson MeasureTheory TopologicalSpace
open scoped ENNReal

abbrev SpaceTime (N T : ℕ) := (ZMod T → Wilson.Config N) × (ZMod T → Wilson.Gauge N)

def slice {N T : ℕ} (x : SpaceTime N T) : Wilson.Config N := x.1 0

theorem measurable_slice (N T : ℕ) : Measurable (@slice N T) :=
  (measurable_pi_apply 0).comp measurable_fst

/-- The unit quaternions form a compact topological group. -/
instance instCompactSpaceSU2 : CompactSpace SU2 := by
  have emb : Topology.IsEmbedding (fun q : SU2 => (q : Quaternion ℝ)) :=
    Topology.IsEmbedding.subtypeVal
  have hr : Set.range (fun q : SU2 => (q : Quaternion ℝ)) =
      Metric.sphere (0 : Quaternion ℝ) 1 := by
    ext q
    rw [Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨u, rfl⟩
      rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_eq_one, Real.sqrt_one]
    · intro h
      have hn : Quaternion.normSq q = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, h, one_mul]
      have hu : q ∈ unitary (Quaternion ℝ) := by
        simp [unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hn]
      exact ⟨⟨q, hu⟩, rfl⟩
  rw [← isCompact_univ_iff, emb.isCompact_iff, Set.image_univ, hr]
  exact isCompact_sphere _ _

instance instTopologicalGroupSU2 : IsTopologicalGroup SU2 where
  continuous_inv := by
    have hc : Continuous (fun q : SU2 => star (q : Quaternion ℝ)) :=
      continuous_subtype_val.star
    exact hc.subtype_mk fun q => unitary.star_mem q.property

private def wholeGroup : PositiveCompacts SU2 :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Haar measure normalized on the whole group, rather than an arbitrary compact set. -/
def linkHaar : Measure SU2 := Measure.haarMeasure wholeGroup

instance linkHaar_invariant : Measure.IsMulLeftInvariant linkHaar := by
  unfold linkHaar
  infer_instance

instance linkHaar_probability : IsProbabilityMeasure linkHaar :=
  ⟨Measure.haarMeasure_self (K₀ := wholeGroup)⟩

private def copies (ι : Type) [Fintype ι] {X : Type} [MeasurableSpace X]
    (μ : Measure X) : Measure (ι → X) := Measure.pi fun _ : ι => μ

private instance copies_probability (ι : Type) [Fintype ι] {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (copies ι μ) :=
  Measure.pi.instIsProbabilityMeasure fun _ : ι => μ

/-- Independent Haar coordinates for every spatial and temporal link. -/
def productHaar (N T : ℕ) [NeZero N] [NeZero T] : Measure (SpaceTime N T) :=
  (copies (ZMod T) (copies (Vertex N) (copies (Fin 2) linkHaar))).prod
    (copies (ZMod T) (copies (Vertex N) linkHaar))

instance productHaar_probability (N T : ℕ) [NeZero N] [NeZero T] :
    IsProbabilityMeasure (productHaar N T) := by
  unfold productHaar
  infer_instance

abbrev SlabKernel (N : ℕ) := Config N → Config N → ℝ

theorem continuous_gauge (N : ℕ) :
    Continuous (fun p : Gauge N × Config N => gauge p.1 p.2) := by
  refine continuous_pi fun x => continuous_pi fun i => ?_
  exact (((continuous_apply x).comp continuous_fst).mul
    ((continuous_apply i).comp ((continuous_apply x).comp continuous_snd))).mul
    ((continuous_apply (x + axis i)).comp continuous_fst).inv

variable {N T : ℕ} [NeZero N] [NeZero T]

/-- Periodicity is implemented by addition in the cyclic time index. -/
def slabWeight (K : SlabKernel N) (x : SpaceTime N T) : ℝ :=
  ∏ j : ZMod T, K (x.1 j) (gauge (x.2 j) (x.1 (j + 1)))

omit [NeZero N] in
theorem slabWeight_pos (K : SlabKernel N) (hK : ∀ U V, 0 < K U V)
    (x : SpaceTime N T) : 0 < slabWeight K x :=
  Finset.prod_pos fun _ _ => hK _ _

omit [NeZero N] [NeZero T] in
private theorem continuous_upper (j : ZMod T) :
    Continuous (fun x : SpaceTime N T => gauge (x.2 j) (x.1 (j + 1))) := by
  have h₁ : Continuous (fun x : SpaceTime N T => x.2 j) :=
    (continuous_apply j).comp continuous_snd
  have h₂ : Continuous (fun x : SpaceTime N T => x.1 (j + 1)) :=
    (continuous_apply (j + 1)).comp continuous_fst
  refine continuous_pi fun x => continuous_pi fun i => ?_
  exact (((continuous_apply x).comp h₁).mul
    ((continuous_apply i).comp ((continuous_apply x).comp h₂))).mul
    ((continuous_apply (x + axis i)).comp h₁).inv

omit [NeZero N] [NeZero T] in
private theorem continuous_factor (K : SlabKernel N) (hK : Continuous (Function.uncurry K))
    (j : ZMod T) :
    Continuous (fun x : SpaceTime N T => K (x.1 j) (gauge (x.2 j) (x.1 (j + 1)))) := by
  have h₁ : Continuous (fun x : SpaceTime N T => x.1 j) :=
    (continuous_apply j).comp continuous_fst
  exact hK.comp (h₁.prodMk (continuous_upper j))

omit [NeZero N] in
theorem continuous_slabWeight (K : SlabKernel N) (hK : Continuous (Function.uncurry K)) :
    Continuous (slabWeight (T := T) K) :=
  continuous_finset_prod (f := fun j (x : SpaceTime N T) =>
    K (x.1 j) (gauge (x.2 j) (x.1 (j + 1)))) Finset.univ fun j _ =>
      continuous_factor K hK j

/-- Act by a gauge transformation that may vary independently at each time slice. -/
def spacetimeGauge (g : ZMod T → Gauge N) (x : SpaceTime N T) : SpaceTime N T :=
  (fun j => gauge (g j) (x.1 j), fun j => g j * x.2 j * (g (j+1))⁻¹)

omit [NeZero N] [NeZero T] in
private theorem gauge_comp (g h : Gauge N) (U : Config N) :
    gauge g (gauge h U) = gauge (g * h) U := by
  funext x i
  simp [gauge, mul_assoc]

omit [NeZero N] in
/-- Simultaneous gauge invariance of a kernel gives independent invariance at each slice. -/
theorem slabWeight_gauge (K : SlabKernel N)
    (hK : ∀ (g : Gauge N) (U V : Config N), K (gauge g U) (gauge g V) = K U V)
    (g : ZMod T → Gauge N) (x : SpaceTime N T) :
    slabWeight K (spacetimeGauge g x) = slabWeight K x := by
  unfold slabWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [spacetimeGauge, gauge_comp, inv_mul_cancel_right, mul_inv_cancel_right]
  rw [← gauge_comp, hK]

def slabPartition (T : ℕ) [NeZero T] (K : SlabKernel N) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (slabWeight K x) ∂productHaar N T

theorem slabPartition_pos (T : ℕ) [NeZero T] (K : SlabKernel N)
    (hc : Continuous (Function.uncurry K)) (hp : ∀ U V, 0 < K U V) :
    0 < slabPartition T K := by
  have hs : Function.support (fun x : SpaceTime N T => ENNReal.ofReal (slabWeight K x)) =
      Set.univ := by
    exact Set.eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (slabWeight_pos K hp x)).ne'
  unfold slabPartition
  rw [lintegral_pos_iff_support (continuous_slabWeight K hc).measurable.ennreal_ofReal,
    hs, measure_univ]
  exact zero_lt_one

theorem slabPartition_lt_top (T : ℕ) [NeZero T] (K : SlabKernel N)
    (hc : Continuous (Function.uncurry K)) : slabPartition T K < ⊤ := by
  have hf : Integrable (slabWeight K) (productHaar N T) :=
    (continuous_slabWeight K hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact hf.lintegral_lt_top

def slabDensity (K : SlabKernel N) (x : SpaceTime N T) : ℝ≥0∞ :=
  (slabPartition T K)⁻¹ * ENNReal.ofReal (slabWeight K x)

theorem measurable_slabDensity (K : SlabKernel N) (hc : Continuous (Function.uncurry K)) :
    Measurable (slabDensity (T := T) K) :=
  measurable_const.mul (continuous_slabWeight K hc).measurable.ennreal_ofReal

theorem slabDensity_pos (K : SlabKernel N) (hc : Continuous (Function.uncurry K))
    (hp : ∀ U V, 0 < K U V) (x : SpaceTime N T) : 0 < slabDensity K x :=
  ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr (slabPartition_lt_top T K hc).ne,
    ENNReal.ofReal_pos.mpr (slabWeight_pos K hp x)⟩

def slabMeasure (T : ℕ) [NeZero T] (K : SlabKernel N) : Measure (SpaceTime N T) :=
  (productHaar N T).withDensity (slabDensity K)

theorem slabMeasure_probability (T : ℕ) [NeZero T] (K : SlabKernel N)
    (hc : Continuous (Function.uncurry K)) (hp : ∀ U V, 0 < K U V) :
    IsProbabilityMeasure (slabMeasure T K) := by
  constructor
  unfold slabMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold slabDensity
  rw [lintegral_const_mul _ (continuous_slabWeight K hc).measurable.ennreal_ofReal]
  exact ENNReal.inv_mul_cancel (slabPartition_pos T K hc hp).ne' (slabPartition_lt_top T K hc).ne

/-- A law with a specified transfer kernel and its normalized density. -/
structure SlabLaw (N T : ℕ) [NeZero N] [NeZero T] where
  kernel : SlabKernel N
  continuous : Continuous (Function.uncurry kernel)
  positive : ∀ U V, 0 < kernel U V
  μ : Measure (SpaceTime N T)
  prob : IsProbabilityMeasure μ
  density : μ = slabMeasure T kernel

/-- No normalization or probability hypothesis is needed for the construction. -/
def SlabLaw.ofKernel (N T : ℕ) [NeZero N] [NeZero T] (K : SlabKernel N)
    (hc : Continuous (Function.uncurry K)) (hp : ∀ U V, 0 < K U V) : SlabLaw N T :=
  ⟨K, hc, hp, slabMeasure T K, slabMeasure_probability T K hc hp, rfl⟩

end KS
