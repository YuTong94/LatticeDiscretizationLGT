import KSRefinement.KernelCycle
import KSRefinement.Parseval

/-!
# From a single transfer step to the thermal trace

The eigenvalue equation is imposed on the unprojected slab kernel at β/T.
For even T, the projected kernel composed T/2 times supplies the half kernel
in Parseval's identity. No action of a kernel on a point mass is assumed.
-/

noncomputable section
namespace KS
open MeasureTheory Wilson Real Function

namespace Kernel

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K H : X → X → ℝ} {ψ : X → ℂ}

/-- Fubini for kernel composition acting on an L¹ wavefunction. -/
theorem comp_action (hk : Continuous (uncurry K)) (hh : Continuous (uncurry H))
    (hψ : Integrable ψ μ) (x : X) :
    (∫ z, (comp μ K H x z : ℂ) * ψ z ∂μ) =
    ∫ y, (K x y : ℂ) * (∫ z, (H y z : ℂ) * ψ z ∂μ) ∂μ := by
  let f := fun z y => ((K x y * H y z : ℝ) : ℂ) * ψ z
  have hc : Continuous (fun p : X × X => ((K x p.2 * H p.2 p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hk.comp (continuous_const.prodMk continuous_snd)).mul
      (hh.comp (continuous_snd.prodMk continuous_fst)))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun p : X × X => ψ p.1) (μ.prod μ) := by
    simpa only [mul_one] using hψ.mul_prod (integrable_const (μ := μ) (1 : ℂ))
  have hf : Integrable (uncurry f) (μ.prod μ) :=
    hi.bdd_mul (c := C) hc.aestronglyMeasurable (ae_of_all _ fun p => hC p (Set.mem_univ _))
  have e := integral_integral_swap hf
  simp only [f, integral_mul_const, integral_complex_ofReal] at e
  simpa only [Complex.ofReal_mul, mul_assoc, integral_const_mul, comp] using e

/-- Exceptional sets may depend on the eigenfunction and on the power. -/
theorem power_action [T2Space X] (hk : Continuous (uncurry K)) (hψ : Integrable ψ μ)
    {r : ℂ} (he : ∀ᵐ x ∂μ, (∫ z, (K x z : ℂ) * ψ z ∂μ) = r * ψ x)
    {m : ℕ} (hm : 0 < m) :
    ∀ᵐ x ∂μ, (∫ z, (power μ K m x z : ℂ) * ψ z ∂μ) = r^m * ψ x := by
  induction m, hm using Nat.le_induction with
  | base => simpa only [power, pow_one] using he
  | succ m hm ih =>
    filter_upwards [ih] with x hx
    rw [power_step hm, comp_action (continuous_power hk m) hk hψ]
    calc
      _ = ∫ y, r * ((power μ K m x y : ℂ) * ψ y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [he] with y hy
        rw [hy, mul_left_comm]
      _ = _ := by rw [integral_const_mul, hx, pow_succ']; ring

end Kernel

variable {N T : ℕ} [NeZero N] [NeZero T] {β : ℝ}
  {S : SpectralData N} {W : SlabLaw N T}

/-- Input on the actual slab used in the Euclidean law. -/
structure Transfer (S : SpectralData N) (β : ℝ) (W : SlabLaw N T) extends GaugeBasis S where
  invariant : ∀ (g : Gauge N) U V, W.kernel (gauge g U) (gauge g V) = W.kernel U V
  symmetric : ∀ U V, W.kernel U V = W.kernel V U
  eigen : ∀ i, ∀ᵐ U ∂spatialHaar N,
    (∫ V, (W.kernel U V : ℂ) * S.ψ i V ∂spatialHaar N) =
      (exp (-(β / T) * S.energy i) : ℂ) * S.ψ i U

namespace Transfer
open Projection (projectedKernel)

theorem half_eigen (d : Transfer S β W) {m : ℕ} (ht : T = m + m) (i : ℕ) :
    ∀ᵐ U ∂spatialHaar N,
      (∫ V, (Kernel.power (spatialHaar N) (projectedKernel W.kernel) m U V : ℂ) *
        S.ψ i V ∂spatialHaar N) = (exp (-β * S.energy i / 2) : ℂ) * S.ψ i U := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  have hm : 0 < m := by have := NeZero.pos T; omega
  have hψ : MemLp (S.ψ i) 2 (spatialHaar N) :=
    (memLp_congr_ae (d.representative i)).mp (Lp.memLp _)
  have he : ∀ᵐ U ∂spatialHaar N,
      (∫ V, (projectedKernel W.kernel U V : ℂ) * S.ψ i V ∂spatialHaar N) =
        (exp (-(β / T) * S.energy i) : ℂ) * S.ψ i U := by
    filter_upwards [d.eigen i] with U hU
    exact (Parseval.projected_action d.toGaugeBasis W.kernel W.continuous i U).trans hU
  have e : (m : ℝ) * (-(β / T) * S.energy i) = -β * S.energy i / 2 := by
    rw [ht, Nat.cast_add, ← two_mul]
    have : (m : ℝ) ≠ 0 := by positivity
    field_simp
  simpa only [← Complex.ofReal_pow, ← Real.exp_natCast_mul, e] using
    Kernel.power_action (Parseval.projected_continuous _ W.continuous)
      (hψ.integrable (by norm_num)) he hm

/-- The same Haar measure is used at intermediate slices and in the physical L² space. -/
def heatDiagonal (d : Transfer S β W) {m : ℕ} (ht : T = m + m) :
    HeatDiagonal S β W := by
  letI : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  letI := Parseval.spatial_left N
  letI := Parseval.spatial_right N
  let P := projectedKernel W.kernel
  have hc := Parseval.projected_continuous W.kernel W.continuous
  have hs := Parseval.projected_symm W.kernel d.invariant d.symmetric
  have hm : 0 < m := by have := NeZero.pos T; omega
  refine d.toGaugeBasis.realDiagonal (Kernel.power (spatialHaar N) P m)
    (Kernel.continuous_power hc m) ?_ (Kernel.symmetric_power hc hs m) (d.half_eigen ht) ?_
  · intro U g V
    cases m with
    | zero => omega
    | succ m =>
      by_cases h : m = 0
      · subst m
        exact Projection.projectedKernel_gauge _ _ _ _
      rw [Kernel.power_step (Nat.pos_of_ne_zero h)]
      simp only [Kernel.comp, P, Projection.projectedKernel_gauge]
  · intro s hms
    let F : Config N → ℝ := s.indicator (fun _ => 1)
    have hf : Measurable F := measurable_const.indicator hms
    have hb : ∀ x, |F x| ≤ 1 := by
      intro x
      by_cases h : x ∈ s <;> simp [F, h]
    refine (Kernel.cycle (μ := spatialHaar N) T hc hf hb).trans ?_
    rw [show Kernel.power (spatialHaar N) P T =
      Kernel.comp (spatialHaar N) (Kernel.power (spatialHaar N) P m)
        (Kernel.power (spatialHaar N) P m) from ht ▸ Kernel.power_add hc hm hm]
    rw [← integral_indicator hms]
    apply integral_congr_ae
    refine ae_of_all _ fun U => ?_
    by_cases h : U ∈ s <;> simp [F, h, Kernel.comp, P]

end Transfer
end KS
