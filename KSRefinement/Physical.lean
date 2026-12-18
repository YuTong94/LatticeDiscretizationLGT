import KSRefinement.Dyadic
import KSRefinement.Hamiltonian

/-!
# The physical inputs to the proposed theorem

A basis is specified by regular representatives of the physical eigenstates
of the Kogut–Susskind differential expression. A separate kernel family
satisfies the heat equation tested against regular functions. We derive the
spectral action, the time-zero marginal and the convergence statement.
SpectralExistence and PhysicalExistence construct both objects. The uniform
multiscale estimates are analyzed separately.
-/

noncomputable section
namespace KS.Hamiltonian
open Wilson MeasureTheory Real ComplexConjugate Set

variable {N T : ℕ} [NeZero N] [NeZero T] {G a β : ℝ}

/-- Regular test functions for the heat equation. -/
structure Test (G a : ℝ) (f : Wave N) : Prop where
  continuous : Continuous f
  domain : Domain f
  image : Continuous (H G a f)

/-- The basis lives in the entire gauge-invariant subspace. Representatives
are specified separately since differentiation requires pointwise functions. -/
structure Spectrum (N : ℕ) [NeZero N] (G a : ℝ) where
  sector : Submodule ℂ (SpatialL2 N)
  physical : ∀ v : SpatialL2 N, v ∈ sector ↔
    ∃ f : Wave N, (∀ᵐ U ∂spatialHaar N, v U = f U) ∧
      ∀ g, ∀ᵐ U ∂spatialHaar N, f (gauge g U) = f U
  basis : HilbertBasis ℕ ℂ sector
  ψ : ℕ → Wave N
  representative : ∀ i, ∀ᵐ U ∂spatialHaar N, (basis i : SpatialL2 N) U = ψ i U
  regular : ∀ i, Continuous (ψ i)
  domain : ∀ i, Domain (ψ i)
  energy : ℕ → ℝ
  eigen : ∀ i U, H G a (ψ i) U = (energy i : ℂ) * ψ i U

namespace Spectrum

variable (B : Spectrum N G a)

theorem test (i : ℕ) : Test G a (B.ψ i) := by
  refine ⟨B.regular i, B.domain i, ?_⟩
  rw [funext (B.eigen i)]
  exact continuous_const.mul (B.regular i)

/-- Haar invariance transfers the physical condition between representatives. -/
theorem invariant (i : ℕ) (g : Gauge N) :
    ∀ᵐ U ∂spatialHaar N, B.ψ i (gauge g U) = B.ψ i U := by
  let := Parseval.spatial_left N
  let := Parseval.spatial_right N
  let L : Config N := fun x _ => g x
  let R : Config N := fun x k => (g (x + axis k))⁻¹
  have hpres : MeasurePreserving (gauge g) (spatialHaar N) (spatialHaar N) :=
    (measurePreserving_mul_right (spatialHaar N) R).comp
      (measurePreserving_mul_left (spatialHaar N) L)
  obtain ⟨f,hf,hg⟩ := (B.physical _).mp (B.basis i).property
  have he : ∀ᵐ U ∂spatialHaar N, B.ψ i U = f U := by
    filter_upwards [B.representative i, hf] with U h k
    exact h.symm.trans k
  filter_upwards [he, hg g, hpres.quasiMeasurePreserving.ae he] with U h₁ h₂ h₃
  exact h₃.trans (h₂.trans h₁.symm)

/-- Normalization of position measurement follows from the Hilbert basis. -/
theorem normalized (i : ℕ) : IsProbabilityMeasure (born (B.ψ i)) := by
  have hψ : MemLp (B.ψ i) 2 (spatialHaar N) :=
    (memLp_congr_ae (B.representative i)).mp (Lp.memLp _)
  have h := Parseval.kernel_norm (B.basis i : SpatialL2 N) (fun U => conj (B.ψ i U))
    (by simpa only [starRingEnd_self_apply] using B.representative i)
  have hn : ‖(B.basis i : SpatialL2 N)‖ = 1 := B.basis.orthonormal.norm_eq_one i
  simp only [hn, one_pow, Complex.norm_conj] at h
  constructor
  rw [born, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ)
      (ae_of_all _ fun _ => sq_nonneg _), ← h, ENNReal.ofReal_one]

def data : SpectralData N :=
  ⟨B.energy, B.ψ, fun i => (B.regular i).measurable, B.invariant, B.normalized⟩

def gaugeBasis : GaugeBasis B.data :=
  ⟨B.sector, B.physical, B.basis, B.representative⟩

end Spectrum

/-- Time zero is the identity. No continuous integral kernel at zero is required. -/
def evolve (K : ℝ → SlabKernel N) (f : Wave N) (t : ℝ) (U : Config N) : ℂ :=
  if t = 0 then f U else ∫ V, (K t U V : ℂ) * f V ∂spatialHaar N

/-- Positive continuous kernels with the generator acting on test functions.
The derivative at zero is taken from the right. -/
structure Heat (N : ℕ) [NeZero N] (G a : ℝ) where
  kernel : ℝ → SlabKernel N
  continuous : ∀ t, 0 < t → Continuous (Function.uncurry (kernel t))
  positive : ∀ t, 0 < t → ∀ U V, 0 < kernel t U V
  symmetric : ∀ t, 0 < t → ∀ U V, kernel t U V = kernel t V U
  invariant : ∀ t, 0 < t → ∀ (g : Gauge N) U V,
    kernel t (gauge g U) (gauge g V) = kernel t U V
  generator : ∀ f, Test G a f → ∀ U t, 0 ≤ t →
    HasDerivWithinAt (fun s => evolve kernel f s U)
      (-evolve kernel (H G a f) t U) (Ici 0) t

/-- Integrating factor for a single energy level. -/
private theorem exponential {u : ℝ → ℂ} {E : ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (-((E : ℂ) * u t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : u t = (exp (-t * E) : ℂ) * u 0 := by
  let f := fun s : ℝ => (exp (s * E) : ℂ) * u s
  have h (s : ℝ) (hs : s ∈ Ici (0:ℝ)) : HasDerivWithinAt f 0 (Ici 0) s := by
    have d := (((hasDerivAt_id s).mul_const E).exp.ofReal_comp).hasDerivWithinAt (s := Ici 0)
    apply (d.mul (hu s hs)).congr_deriv
    simp only [id_eq, Complex.ofReal_mul, one_mul]
    ring
  have heq : f t = f 0 := by
    refine (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (h s hs).differentiableWithinAt) ?_ ht self_mem_Ici
    intro s hs
    rw [(h s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ hs)]
    ext
    simp
  simp only [f, zero_mul, exp_zero, Complex.ofReal_one, one_mul] at heq
  rw [← heq, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add]
  simp

namespace Heat

variable (K : Heat N G a)

theorem action_of_eigen (f : Wave N) (hf : Test G a f) {E : ℝ}
    (he : ∀ V, H G a f V = (E : ℂ) * f V) (U : Config N) {t : ℝ} (ht : 0 < t) :
    (∫ V, (K.kernel t U V : ℂ) * f V ∂spatialHaar N) =
      (exp (-t * E) : ℂ) * f U := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun r => evolve K.kernel f r U)
      (-((E : ℂ) * evolve K.kernel f s U)) (Ici 0) s := by
    apply (K.generator f hf U s hs).congr_deriv
    by_cases hz : s = 0
    · simp [evolve,hz,he]
    simp only [evolve,ite_eq_right hz,he]
    rw [← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  simpa only [evolve,ite_eq_right ht.ne',ite_true] using exponential hd ht.le

theorem action (B : Spectrum N G a) (i : ℕ) (U : Config N) {t : ℝ} (ht : 0 < t) :
    (∫ V, (K.kernel t U V : ℂ) * B.ψ i V ∂spatialHaar N) =
      (exp (-t * B.energy i) : ℂ) * B.ψ i U :=
  K.action_of_eigen _ (B.test i) (B.eigen i) U ht

/-- A slab always has width β/T, where T is the current time count. -/
def law (T : ℕ) [NeZero T] (hβ : 0 < β) : SlabLaw N T :=
  SlabLaw.ofKernel N T (K.kernel (β / T)) (K.continuous _ (div_pos hβ (Nat.cast_pos.mpr (NeZero.pos T))))
    (K.positive _ (div_pos hβ (Nat.cast_pos.mpr (NeZero.pos T))))

def transfer (T : ℕ) [NeZero T] (hβ : 0 < β) (B : Spectrum N G a) :
    Transfer B.data β (K.law T hβ) :=
  let ht := div_pos hβ (Nat.cast_pos.mpr (NeZero.pos T) : (0:ℝ) < T)
  ⟨B.gaugeBasis, K.invariant _ ht, K.symmetric _ ht,
    fun i => ae_of_all _ fun U => K.action B i U ht⟩

end Heat

end KS.Hamiltonian
