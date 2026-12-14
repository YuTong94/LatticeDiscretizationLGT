import KSRefinement.Main
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# From a spectral diagonal identity to the normalized Gibbs series

The input identity concerns the *unnormalized measure*, independently of the
choice of observable. No partition sum, summability, or identity of normalized
expectations is assumed. Constructing the eigenfunctions of the Hamiltonian and
identifying the diagonal of its projected heat kernel are separate obligations.
-/

noncomputable section
open MeasureTheory Real Filter Topology
open scoped ENNReal
namespace KS
open Wilson

/-- Product of the spatial link Haar probability measures. -/
def spatialHaar (N : ℕ) [NeZero N] : Measure (Config N) :=
  Measure.pi fun _ : Vertex N => Measure.pi fun _ : Fin 2 => linkHaar

/-- Position measurement in a wavefunction. -/
def born {N : ℕ} [NeZero N] (ψ : Config N → ℂ) : Measure (Config N) :=
  (spatialHaar N).withDensity fun U => ENNReal.ofReal (‖ψ U‖ ^ 2)

/-- Data expected from an energy basis of the physical sector. The arguments
use normalization and the diagonal identity, without invoking completeness. -/
structure SpectralData (N : ℕ) [NeZero N] where
  energy : ℕ → ℝ
  ψ : ℕ → Config N → ℂ
  measurable : ∀ i, Measurable (ψ i)
  physical : ∀ i g, ∀ᵐ U ∂spatialHaar N, ψ i (gauge g U) = ψ i U
  normalized : ∀ i, IsProbabilityMeasure (born (ψ i))

variable {N T : ℕ} [NeZero N] [NeZero T]

def unnormalized (T : ℕ) [NeZero T] (K : SlabKernel N) :=
  (productHaar N T).withDensity fun x => ENNReal.ofReal (slabWeight K x)

theorem unnormalized_mass (T : ℕ) [NeZero T] (K : SlabKernel N) :
    unnormalized T K Set.univ = slabPartition T K := by
  rw [unnormalized, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rfl

theorem SlabLaw.normalize (W : SlabLaw N T) :
    W.μ = (slabPartition T W.kernel)⁻¹ • unnormalized T W.kernel := by
  rw [W.density]
  exact withDensity_smul _ (continuous_slabWeight W.kernel W.continuous).measurable.ennreal_ofReal

namespace SpectralData
variable (S : SpectralData N) (β : ℝ)

def weight (i : ℕ) : ℝ := exp (-β * S.energy i)

def component (i : ℕ) := ENNReal.ofReal (S.weight β i) • born (S.ψ i)

def expect (i : ℕ) (f : Config N → ℝ) := ∫ U, ‖S.ψ i U‖ ^ 2 * f U ∂spatialHaar N

def gibbs (f : Config N → ℝ) :=
  (∑' i, S.weight β i * S.expect i f) / (∑' i, S.weight β i)

/-- An unnormalized spectral expansion of the time-zero marginal.
This is an assumption on the slab kernel and the putative energy data. -/
def Diagonal (W : SlabLaw N T) : Prop :=
  (unnormalized T W.kernel).map slice = Measure.sum (S.component β)

theorem component_integral (i : ℕ) (f : Config N → ℝ) :
    (∫ U, f U ∂S.component β i) = S.weight β i * S.expect i f := by
  rw [component, integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ S.weight β i from (exp_pos _).le), smul_eq_mul]
  congr 1
  rw [born, integral_withDensity_eq_integral_toReal_smul
    ((S.measurable i).norm.pow_const 2).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, expect]

variable {S β} {W : SlabLaw N T}

theorem Diagonal.series (h : S.Diagonal β W)
    {f : Config N → ℝ} (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) :
    HasSum (fun i => S.weight β i * S.expect i f)
      (∫ u, f (slice u) ∂unnormalized T W.kernel) := by
  letI : IsFiniteMeasure (unnormalized T W.kernel) :=
    ⟨by rw [unnormalized_mass]; exact slabPartition_lt_top _ _ W.continuous⟩
  have hi := Comparison.integrable_unit ((unnormalized T W.kernel).map slice) hf hb
  rw [← integral_map (measurable_slice N T).aemeasurable hf.aestronglyMeasurable]
  rw [Diagonal] at h
  rw [h] at hi ⊢
  simpa only [component_integral] using hasSum_integral_measure hi

theorem Diagonal.partition (h : S.Diagonal β W) :
    HasSum (S.weight β) (slabPartition T W.kernel).toReal := by
  have hl := h.series (f := fun _ => 1) measurable_const (fun _ => by simp)
  have he (i : ℕ) : S.expect i (fun _ => 1) = 1 := by
    letI := S.normalized i
    have ha := S.component_integral β i (fun _ => 1)
    rw [component, integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ S.weight β i from (exp_pos _).le),
      smul_eq_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at ha
    exact (mul_left_cancel₀ (show S.weight β i ≠ 0 from (exp_pos _).ne') ha).symm
  simpa only [he, mul_one, integral_const, Measure.real, unnormalized_mass, smul_eq_mul] using hl

theorem Diagonal.partition_pos (h : S.Diagonal β W) :
    0 < ∑' i, S.weight β i := by
  rw [h.partition.tsum_eq]
  exact ENNReal.toReal_pos (slabPartition_pos _ _ W.continuous W.positive).ne'
    (slabPartition_lt_top _ _ W.continuous).ne

theorem Diagonal.gibbs_eq (h : S.Diagonal β W)
    {f : Config N → ℝ} (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) :
    S.gibbs β f = ∫ u, f (slice u) ∂W.μ := by
  rw [gibbs, (h.series hf hb).tsum_eq, h.partition.tsum_eq,
    W.normalize, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

end SpectralData

def thermal (D : Lattice N T) (β : ℝ) (S : ∀ j : ℕ, SpectralData (N * 2^j))
    (γ : List Rectangle) (n : ℕ) :=
  (S n).gibbs β (observable (D.flow n) (γ.map (Rectangle.onMesh N n)))

/-- Conditional theorem with a concrete sequence of normalized spectral sums. -/
theorem thermal_convergence (D : Lattice N T) (γ : List Rectangle)
    {β : ℝ} (S : ∀ j : ℕ, SpectralData (N * 2^j))
    (h : ∀ j, (S j).Diagonal β (D.laws j)) (E : Estimates (D.family γ) N) :
    ∃ C, Conclusion N (thermal D β S γ) C E.P.c := by
  have heq : thermal D β S γ = (D.family γ).correlation := by
    funext j
    exact (h j).gibbs_eq (measurable_observable _ (D.measurable j) _)
      (abs_observable_le_one _ _)
  rw [heq]
  exact wilson_convergence D γ E

end KS
