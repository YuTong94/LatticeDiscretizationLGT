import KSRefinement.HeatTrotter
import KSRefinement.StrictKernel

/-!
# Convergence on every measurable event

Retain the exact partition function for all indices. This permits
the same scaling of the representing measures throughout the limit.
-/

noncomputable section
namespace KS
open Wilson MeasureTheory Filter Topology Set Function
open scoped ENNReal

variable {N T : ℕ} [NeZero N] [NeZero T]

theorem slabMeasure_real {K : SlabKernel N} (hc : Continuous (uncurry K))
    (hp : ∀ U V, 0 < K U V) {A : Set (SpaceTime N T)} (hA : MeasurableSet A) :
    (slabMeasure T K).real A =
      ((slabPartition T K)⁻¹).toReal * ∫ X in A, slabWeight K X ∂productHaar N T := by
  rw [Measure.real_def,slabMeasure,withDensity_apply _ hA]
  unfold slabDensity
  rw [lintegral_const_mul _ (continuous_slabWeight K hc).measurable.ennreal_ofReal,
    ENNReal.toReal_mul,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun X => (slabWeight_pos K hp X).le))
      (continuous_slabWeight K hc).aestronglyMeasurable]

namespace Hamiltonian.Poly.Family
variable {G a t : ℝ} {hG : 0 < G} (B : Family N hG a) (P : Family N hG 0)

theorem trotter_weight (ht : 0 < t) (X : SpaceTime N T) :
    Tendsto (fun j => slabWeight (P.trotter a t j) X) atTop (𝓝 (slabWeight (B.k t) X)) := by
  unfold slabWeight
  exact tendsto_finset_prod _ (fun i _ => (B.uniform_kernel P ht).tendsto_at
    (X.1 i,gauge (X.2 i) (X.1 (i+1))))

theorem trotter_dominated (a : ℝ) (ht : 0 < t) (j : ℕ) (X : SpaceTime N T) :
    ‖slabWeight (P.trotter a t j) X‖ ≤ slabWeight (P.k t) X := by
  have h := P.trotter_le a ht j
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ slabWeight (P.trotter a t j) X from
    Finset.prod_nonneg (fun _ _ => (h _ _).1))]
  exact Finset.prod_le_prod (fun _ _ => (h _ _).1) (fun _ _ => (h _ _).2)

theorem event_limit (ht : 0 < t) {A : Set (SpaceTime N T)} (hA : MeasurableSet A) :
    Tendsto (fun j => ((slabPartition T (B.k t))⁻¹).toReal *
      ∫ X in A, slabWeight (P.trotter a t j) X ∂productHaar N T) atTop
        (𝓝 ((slabMeasure T (B.k t)).real A)) := by
  rw [slabMeasure_real (B.continuous_k t) (B.strict ht) hA]
  apply tendsto_const_nhds.mul
  exact tendsto_integral_of_dominated_convergence (slabWeight (P.k t))
    (fun j => (continuous_slabWeight _ (P.trotter_continuous _ _ _)).aestronglyMeasurable)
    ((continuous_slabWeight _ (P.continuous_k t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun j => ae_of_all _ (P.trotter_dominated a ht j))
    (ae_of_all _ (B.trotter_weight P ht))

end Hamiltonian.Poly.Family
end KS
