import KSRefinement.KSReflection

/-!
# Reflection on complex functions of one closed half

The vertex-plane construction gives Gram limits for finite families
of events. The argument below first uses a finite complex quadratic
form, including the case of a singular Gram matrix.
-/

noncomputable section
namespace KS.Plane
open MeasureTheory Filter Topology
open scoped ComplexOrder ComplexConjugate

variable {N T : ℕ} {P : Plane} {μ : Measure (SpaceTime N T)}
  {I : Type} [Fintype I] {A : I → Set (SpaceTime N T)}

/-- A finite linear combination of half-space indicators has a real,
nonnegative reflected square. -/
theorem Gram.quadratic (H : P.Gram μ A) (c : I → ℂ) :
    0 ≤ ∑ i, ∑ j, (conj (c i) * c j) * (μ.real (A i ∩ P.onGrid ⁻¹' A j) : ℂ) := by
  have ht (i j : I) := ((Complex.continuous_ofReal.tendsto _).comp
    (H.limit i j)).const_mul (conj (c i) * c j)
  refine ge_of_tendsto' (tendsto_finset_sum Finset.univ fun i _ =>
    tendsto_finset_sum Finset.univ fun j _ => ht i j) fun k => ?_
  let u (i j : I) (x : H.X k) := conj (c i) * c j * ((H.f k i x * H.f k j x : ℝ) : ℂ)
  have hi (i j : I) : Integrable (u i j) (H.ν k) :=
    (H.integrable k i j).ofReal.const_mul _
  have he (i j : I) : ∫ x, u i j x ∂H.ν k =
      conj (c i) * c j * ((∫ x, H.f k i x * H.f k j x ∂H.ν k : ℝ) : ℂ) := by
    unfold u
    rw [integral_const_mul,integral_complex_ofReal]
  change 0 ≤ ∑ i, ∑ j, conj (c i) * c j * ((∫ x, H.f k i x * H.f k j x ∂H.ν k : ℝ) : ℂ)
  simp_rw [← he]
  have hi' (i : I) : Integrable (fun x => ∑ j, u i j x) (H.ν k) :=
    integrable_finset_sum _ fun j _ => hi i j
  simp_rw [← integral_finset_sum (f := fun j x => u _ j x) _ (fun j _ => hi _ j)]
  rw [← integral_finset_sum _ (fun i _ => hi' i)]
  apply integral_nonneg
  intro x
  have hp := star_mul_self_nonneg (∑ i, c i * (H.f k i x : ℂ))
  rw [Complex.star_def,map_sum,Finset.sum_mul] at hp
  refine hp.trans_eq ?_
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun j => ?_
  simp only [u,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

end KS.Plane
