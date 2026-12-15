import KSRefinement.HalfSpaceGram

/-!
# Bounded measurable observables and reflection positivity

Simple approximations are taken in the range of an observable, so all
their level sets still depend only on links in the same closed half.
-/

noncomputable section
namespace KS.Plane
open MeasureTheory Filter Topology Grid Binary
open scoped ComplexOrder ComplexConjugate

variable {N T : ℕ} [NeZero N] [NeZero T] {μ : Measure (SpaceTime N T)} [IsFiniteMeasure μ]

/-- Dependence on the links of the closed half, including links lying
on its two boundary planes. -/
def LocalTo (P : Plane) (f : SpaceTime N T → ℂ) : Prop :=
  ∀ U V, Agree (P.zone N T) (lift U) (lift V) → f U = f V

theorem Positive.simple (h : Positive μ) (P : Plane)
    (f : SpaceTime N T → ℂ) (hf : Measurable f) (hs : P.LocalTo f)
    (g : SimpleFunc ℂ ℂ) :
    0 ≤ ∫ U, conj (g (f U)) * g (f (P.onGrid U)) ∂μ := by
  classical
  let A (i : g.range) := {U | g (f U) = i.val}
  have hm (i : g.range) : MeasurableSet (A i) :=
    hf (g.measurableSet_fiber _)
  have ha (i : g.range) : P.Supported (A i) := by
    intro U V huv
    simp only [A,Set.mem_setOf_eq,hs _ _ huv]
  obtain ⟨H⟩ := h P A hm ha
  let E (i j : g.range) := A i ∩ P.onGrid ⁻¹' A j
  have he (i j : g.range) : MeasurableSet (E i j) :=
    (hm i).inter (P.measurable_onGrid (hm j))
  let v (i j : g.range) := (E i j).indicator (fun _ => conj i.val * j.val)
  have hv (i j : g.range) : Integrable (v i j) μ :=
    (integrable_const _).indicator (he i j)
  have hi (i : g.range) : Integrable (fun U => ∑ j, v i j U) μ :=
    integrable_finset_sum _ fun j _ => hv i j
  have hsum (U) : conj (g (f U)) * g (f (P.onGrid U)) = ∑ i, ∑ j, v i j U := by
    let b (V) : g.range := ⟨g (f V),g.mem_range_self _⟩
    rw [Finset.sum_eq_single_of_mem (b U) (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem (b (P.onGrid U)) (Finset.mem_univ _)]
      · unfold v
        rw [Set.indicator_of_mem (show U ∈ E (b U) (b (P.onGrid U)) from ⟨rfl,rfl⟩)]
      · exact fun j _ hj => Set.indicator_of_not_mem (fun hu : U ∈ E (b U) j =>
          hj (Subtype.ext (Eq.symm hu.2))) _
    exact fun i _ hi' => Finset.sum_eq_zero fun j _ =>
      Set.indicator_of_not_mem (fun hu : U ∈ E i j => hi' (Subtype.ext (Eq.symm hu.1))) _
  simp_rw [hsum]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  refine (H.quadratic (fun i => i.val)).trans_eq ?_
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [integral_finset_sum _ (fun j _ => hv i j)]
  refine Fintype.sum_congr _ _ fun j => ?_
  unfold v
  rw [integral_indicator_const _ (he i j),Complex.real_smul,mul_comm]

/-- Reflection positivity for all bounded measurable complex observables
of one half. The complex order also asserts that the integral is real. -/
theorem Positive.observable (h : Positive μ) (P : Plane)
    (f : SpaceTime N T → ℂ) (hf : Measurable f) (hs : P.LocalTo f)
    {B : ℝ} (hb : ∀ U, ‖f U‖ ≤ B) :
    0 ≤ ∫ U, conj (f U) * f (P.onGrid U) ∂μ := by
  let g := SimpleFunc.approxOn (id : ℂ → ℂ) measurable_id Set.univ 0 (Set.mem_univ _)
  have ht (z : ℂ) : Tendsto (fun n => g n z) atTop (𝓝 z) :=
    SimpleFunc.tendsto_approxOn (x := z) measurable_id (Set.mem_univ _)
      (subset_closure (Set.mem_univ _))
  have hg (n : ℕ) (U) : ‖g n (f U)‖ ≤ B+B :=
    (SimpleFunc.norm_approxOn_zero_le measurable_id (Set.mem_univ _) _ _).trans
      (add_le_add (hb U) (hb U))
  let F (n : ℕ) (U) := conj (g n (f U)) * g n (f (P.onGrid U))
  have hm (n : ℕ) : Measurable (F n) := by
    have hx := (g n).measurable.comp hf
    exact (continuous_star.measurable.comp hx).mul (hx.comp P.measurable_onGrid)
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence
    (F := F) (fun _ => (B+B)*(B+B)) (fun n => (hm n).aestronglyMeasurable)
    (integrable_const _) ?_ ?_) (fun n => h.simple P f hf hs (g n))
  · refine fun n => Eventually.of_forall fun U => ?_
    simp only [F,norm_mul,RCLike.norm_conj]
    exact mul_le_mul (hg n _) (hg n _) (norm_nonneg _) ((norm_nonneg _).trans (hg n U))
  exact Eventually.of_forall fun U =>
    ((continuous_star.tendsto _).comp (ht (f U))).mul (ht (f (P.onGrid U)))

end KS.Plane

namespace KS.Model
open MeasureTheory Trial
open scoped ComplexOrder ComplexConjugate

/-- The exact anisotropic slab law, before any regularity restrictions. -/
theorem reflection_observable {N T n : ℕ} [NeZero N] [NeZero T] (M : Model N)
    (hn : 2 ≤ n) (P : Plane) (f : States N T n → ℂ)
    (hf : Measurable f) (hs : P.LocalTo f) {B : ℝ} (hb : ∀ U, ‖f U‖ ≤ B) :
    0 ≤ ∫ U, conj (f U) * f (P.onGrid U) ∂((M.lattice T).laws n).μ := by
  letI := ((M.lattice T).laws n).prob
  exact (M.reflection_positive T hn).observable P f hf hs hb

end KS.Model
