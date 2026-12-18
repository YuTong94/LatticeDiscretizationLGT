import KSRefinement.GibbsTrace
import KSRefinement.ResponseConvergence

/-!
# Operator trace formulation of (P)

The spectral Gibbs operator acts on the physical subspace at each mesh.
Multiplication by the product of flowed loop traces preserves this subspace.
The normalized operator trace is independent of the basis at every mesh.
-/

noncomputable section
namespace KS
open MeasureTheory Wilson
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N] {G a : ℝ}

/-- Gauge-invariant real multiplication observable of norm at most one. -/
structure Insertion (N : ℕ) [NeZero N] where
  f : Config N → ℝ
  measurable : Measurable f
  unit : ∀ U, |f U| ≤ 1
  invariant : ∀ g U, f (gauge g U) = f U

namespace Insertion
variable (F : Insertion N) (B : Hamiltonian.Spectrum N G a)

private theorem bound (U : Config N) (z : ℂ) : ‖(F.f U : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (F.unit U)

private theorem integrable (x : B.sector) :
    MemLp (fun U => (F.f U : ℂ) * (x.val U)) 2 (spatialHaar N) :=
  (Lp.memLp x.val).of_le
    ((Complex.continuous_ofReal.measurable.comp F.measurable).aestronglyMeasurable.mul (Lp.memLp x.val).aestronglyMeasurable)
    (ae_of_all _ fun U => F.bound U _)

private def act (x : B.sector) : B.sector := by
  refine ⟨(F.integrable B x).toLp _, (B.physical _).mpr ?_⟩
  obtain ⟨φ,hφ,hg⟩ := (B.physical _).mp x.property
  refine ⟨fun U => (F.f U : ℂ) * φ U, ?_, ?_⟩
  · filter_upwards [(F.integrable B x).coeFn_toLp, hφ] with U hx he
    exact hx.trans (congrArg ((F.f U : ℂ) * ·) he)
  · intro g
    filter_upwards [hg g] with U h
    rw [F.invariant, h]

private theorem pointwise (x : B.sector) :
    ∀ᵐ U ∂spatialHaar N, (F.act B x).val U = (F.f U : ℂ) * x.val U :=
  (F.integrable B x).coeFn_toLp

private def linear : B.sector →ₗ[ℂ] B.sector where
  toFun := F.act B
  map_add' x y := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [F.pointwise B (x+y), F.pointwise B x, F.pointwise B y,
      Lp.coeFn_add x.val y.val, Lp.coeFn_add (F.act B x).val (F.act B y).val]
      with U h h₁ h₂ hx hy
    exact h.trans (by rw [Submodule.coe_add, hx, Pi.add_apply, mul_add, ← h₁, ← h₂]; exact hy.symm)
  map_smul' c x := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [F.pointwise B (c • x), F.pointwise B x, Lp.coeFn_smul c x.val,
      Lp.coeFn_smul c (F.act B x).val] with U h h₁ hx hy
    refine h.trans (Eq.trans ?_ hy.symm)
    rw [Submodule.coe_smul_of_tower, hx, Pi.smul_apply, Pi.smul_apply, h₁, smul_eq_mul,
      smul_eq_mul, mul_left_comm]

def multiplier : B.sector →L[ℂ] B.sector :=
  (F.linear B).mkContinuous 1 (by
    intro x
    rw [one_mul]
    change ‖(F.act B x).val‖ ≤ ‖x.val‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [F.pointwise B x] with U h
    rw [h]
    exact F.bound U _)

theorem multiplier_apply (x : B.sector) :
    ∀ᵐ U ∂spatialHaar N, (F.multiplier B x).val U = (F.f U : ℂ) * x.val U :=
  F.pointwise B x

theorem diagonal (i : ℕ) :
    ⟪B.basis i, F.multiplier B (B.basis i)⟫_ℂ = (B.data.expect i F.f : ℂ) := by
  rw [Submodule.coe_inner, L2.inner_def, SpectralData.expect, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [F.multiplier_apply B (B.basis i), B.representative i] with U h hψ
  rw [h, hψ, RCLike.inner_apply]
  change (F.f U : ℂ) * B.ψ i U * (starRingEnd ℂ) (B.ψ i U) =
    ((‖B.ψ i U‖ ^ 2 * F.f U : ℝ) : ℂ)
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul, mul_comm]

end Insertion

namespace Model
variable (M : Model N) (γ : List Rectangle) (n : ℕ)

def loop : Insertion (N * 2^n) :=
  ⟨M.insertion γ n, measurable_observable _ ((M.lattice 1).measurable n) _,
    abs_observable_le_one _ _, M.insertion_gauge γ n⟩

abbrev Space := (M.spectrum n).sector

def gibbsOperator : M.Space n →L[ℂ] M.Space n :=
  Gibbs.operator (M.spectrum n).basis ((M.spectrum n).data.weight M.β)

def insertionOperator : M.Space n →L[ℂ] M.Space n :=
  (M.loop γ n).multiplier (M.spectrum n)

theorem gibbs_eigen (i : ℕ) :
    M.gibbsOperator n ((M.spectrum n).basis i) =
      (Real.exp (-M.β * (M.spectrum n).energy i) : ℂ) • (M.spectrum n).basis i :=
  Gibbs.eigen _ (fun _ => (Real.exp_pos _).le) (M.partition 1 n).1.summable i

theorem gibbs_trace : Gibbs.HasTrace (M.gibbsOperator n)
    (↑(∑' i, (M.spectrum n).data.weight M.β i) : ℂ) :=
  Gibbs.trace _ (fun _ => (Real.exp_pos _).le) (M.partition 1 n).1.summable

theorem gibbs_trace_pos (b : HilbertBasis ℕ ℂ (M.Space n)) :
    0 < (∑' j, ⟪b j, M.gibbsOperator n (b j)⟫_ℂ).re := by
  rw [(M.gibbs_trace n b).tsum_eq, Complex.ofReal_re]
  exact (M.partition 1 n).2

theorem insertion_trace :
    Gibbs.HasTrace ((M.gibbsOperator n).comp (M.insertionOperator γ n))
      (↑(∑' i, (M.spectrum n).data.weight M.β i *
        (M.spectrum n).data.expect i (M.insertion γ n)) : ℂ) := by
  have h := Gibbs.trace_mul (M.spectrum n).basis
    (fun _ => (Real.exp_pos _).le) (M.partition 1 n).1.summable (M.insertionOperator γ n)
  rw [Complex.ofReal_tsum]
  simp only [insertionOperator, Insertion.diagonal, Complex.ofReal_mul] at h ⊢
  exact h

/-- Any countable physical basis can be used at each lattice spacing. -/
def traceRatio (b : HilbertBasis ℕ ℂ (M.Space n)) : ℂ :=
  (∑' j, ⟪b j, M.gibbsOperator n (M.insertionOperator γ n (b j))⟫_ℂ) /
    (∑' j, ⟪b j, M.gibbsOperator n (b j)⟫_ℂ)

theorem trace_ratio (b : HilbertBasis ℕ ℂ (M.Space n)) :
    M.traceRatio γ n b = (M.correlation γ n : ℂ) := by
  unfold traceRatio correlation SpectralData.gibbs
  rw [Complex.ofReal_div, (M.gibbs_trace n b).tsum_eq]
  exact congrArg (· / _) (M.insertion_trace γ n b).tsum_eq

variable (T : ℕ) [NeZero T]

theorem trace_refinement (b : ∀ k, HilbertBasis ℕ ℂ (M.Space k))
    (W : Construction (M.lattice T) γ) :
    RefinementBound (fun k => (M.traceRatio γ k (b k)).re) M.L M.a₀ := by
  simp only [trace_ratio, Complex.ofReal_re]
  exact M.spatial_refinement T γ W

theorem response_trace_refinement (b : ∀ k, HilbertBasis ℕ ℂ (M.Space k))
    (W : ResponseConstruction (M.lattice T) γ) :
    RefinementBound (fun k => (M.traceRatio γ k (b k)).re) M.L M.a₀ := by
  simp only [trace_ratio, Complex.ofReal_re]
  exact M.response_refinement T γ W

end Model
end KS
