import KSRefinement.HeatTrace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The heat diagonal from Parseval in the physical Hilbert space

A row of the projected half-heat kernel is tested against the physical
energy basis. We use its complex conjugate as the Riesz representative,
since Mathlib's inner product is conjugate linear in its first argument.
The eigenvalue equation at half time and Parseval determine the diagonal
at full time. For real symmetric kernels this is the diagonal of the
composition of two copies. The spectral basis and the eigenvalue equations
must still be supplied by the Hamiltonian theory.
-/

noncomputable section
namespace KS
open MeasureTheory Wilson ComplexConjugate Real
open scoped InnerProductSpace

namespace Parseval

/-- Parseval with real summands for a complex Hilbert basis. -/
theorem squares {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ℕ ℂ E) (x : E) :
    HasSum (fun i => ‖⟪x, b i⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  apply Complex.hasSum_ofReal.mp
  have h := b.hasSum_inner_mul_inner x x
  rw [inner_self_eq_norm_sq_to_K] at h
  rw [Complex.ofReal_pow]
  refine h.congr_fun ?_
  intro i
  rw [← inner_conj_symm (b i) x, Complex.mul_conj, Complex.sq_norm]

/-- Taking squared norms converts a half-temperature eigenvalue to the full weight. -/
theorem half_weight (β E : ℝ) (z : ℂ) :
    ‖(exp (-β * E / 2) : ℂ) * z‖ ^ 2 = exp (-β * E) * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sq (exp _), ← Real.exp_add, add_halves]

/-- The diagonal of K K* is the squared L² norm of a row. -/
theorem kernel_norm {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (x : Lp ℂ 2 μ) (K : Z → ℂ) (hx : ∀ᵐ v ∂μ, x v = conj (K v)) :
    ‖x‖ ^ 2 = ∫ v, ‖K v‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
  rw [L2.inner_def] at h
  refine h.symm.trans (integral_congr_ae ?_)
  filter_upwards [hx] with v hv
  rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv, Complex.norm_conj]

end Parseval

variable {N T : ℕ} [NeZero N] [NeZero T] {β : ℝ}

abbrev SpatialL2 (N : ℕ) [NeZero N] := Lp ℂ 2 (spatialHaar N)

/-- The basis is complete in the gauge-invariant subspace. Membership is
specified using a representative, so it makes sense for equivalence classes. -/
structure GaugeBasis (S : SpectralData N) where
  sector : Submodule ℂ (SpatialL2 N)
  physical : ∀ v : SpatialL2 N, v ∈ sector ↔
    ∃ f : Config N → ℂ, (∀ᵐ U ∂spatialHaar N, v U = f U) ∧
      ∀ g, ∀ᵐ U ∂spatialHaar N, f (gauge g U) = f U
  basis : HilbertBasis ℕ ℂ sector
  representative : ∀ i, ∀ᵐ U ∂spatialHaar N,
    (basis i : SpatialL2 N) U = S.ψ i U

/-- Pointwise input on the half kernel. There is no diagonal expansion or
summability assumption. The exceptional set may depend on the eigenstate. -/
structure HalfHeat (S : SpectralData N) (β : ℝ) (K : Config N → Config N → ℂ)
    extends GaugeBasis S where
  rows : ∀ᵐ U ∂spatialHaar N, MemLp (fun V => conj (K U V)) 2 (spatialHaar N)
  invariant : ∀ᵐ U ∂spatialHaar N, ∀ g, ∀ᵐ V ∂spatialHaar N, K U (gauge g V) = K U V
  eigen : ∀ i, ∀ᵐ U ∂spatialHaar N,
    (∫ V, K U V * S.ψ i V ∂spatialHaar N) =
      (exp (-β * S.energy i / 2) : ℂ) * S.ψ i U

variable {S : SpectralData N} {K : Config N → Config N → ℂ}

/-- The expansion holds simultaneously across all energy levels, off a
single null set in the spatial configuration. -/
theorem HalfHeat.expansion (h : HalfHeat S β K) :
    ∀ᵐ U ∂spatialHaar N, HasSum (fun i => S.weight β i * ‖S.ψ i U‖ ^ 2)
      (∫ V, ‖K U V‖ ^ 2 ∂spatialHaar N) := by
  filter_upwards [h.rows, h.invariant, ae_all_iff.mpr h.eigen] with U hr hg he
  let k : Config N → ℂ := fun V => conj (K U V)
  let v : SpatialL2 N := hr.toLp k
  have hv : ∀ᵐ V ∂spatialHaar N, v V = conj (K U V) := hr.coeFn_toLp
  have hm : v ∈ h.sector := by
    refine (h.physical v).mpr ⟨k, hv, ?_⟩
    intro g
    filter_upwards [hg g] with V hV
    exact congrArg conj hV
  let x : h.sector := ⟨v, hm⟩
  have hcoeff (i : ℕ) : ⟪x, h.basis i⟫_ℂ =
      (exp (-β * S.energy i / 2) : ℂ) * S.ψ i U := by
    rw [Submodule.coe_inner, L2.inner_def, ← he i]
    refine integral_congr_ae ?_
    filter_upwards [hv, h.representative i] with V hV hb
    change ⟪v V, (h.basis i : SpatialL2 N) V⟫_ℂ = _
    rw [RCLike.inner_apply, hV, hb, starRingEnd_self_apply, mul_comm]
  have hx : ‖x‖ ^ 2 = ∫ V, ‖K U V‖ ^ 2 ∂spatialHaar N :=
    Parseval.kernel_norm v (K U) hv
  rw [← hx]
  refine (Parseval.squares h.basis x).congr_fun ?_
  intro i
  rw [hcoeff i, Parseval.half_weight, SpectralData.weight]

/-- A continuous, gauge-invariant real kernel has rows in the physical
space. It suffices to check its integral operator on the eigenfunctions. -/
def GaugeBasis.realHalfHeat (b : GaugeBasis S) (P : SlabKernel N)
    (hc : Continuous (Function.uncurry P))
    (hi : ∀ U g V, P U (gauge g V) = P U V)
    (he : ∀ i, ∀ᵐ U ∂spatialHaar N,
      (∫ V, (P U V : ℂ) * S.ψ i V ∂spatialHaar N) =
        (exp (-β * S.energy i / 2) : ℂ) * S.ψ i U) :
    HalfHeat S β (fun U V => (P U V : ℂ)) := by
  letI : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  refine ⟨b, ae_of_all _ ?_, ae_of_all _ ?_, he⟩
  · intro U
    have hP : Continuous (P U) :=
      hc.comp (show Continuous fun V : Config N => (U, V) from
        continuous_const.prodMk continuous_id)
    have h' : Continuous (fun V => conj (P U V : ℂ)) := by
      simp only [Complex.conj_ofReal]
      exact Complex.continuous_ofReal.comp hP
    exact h'.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro U g
    exact ae_of_all _ (fun V => by rw [hi U g V])

/-- Compose the symmetric half kernel to form the heat diagonal. The
cyclic integral identity is independent of the energy basis. -/
def GaugeBasis.realDiagonal {W : SlabLaw N T} (b : GaugeBasis S) (P : SlabKernel N)
    (hc : Continuous (Function.uncurry P))
    (hi : ∀ U g V, P U (gauge g V) = P U V)
    (hs : ∀ U V, P U V = P V U)
    (he : ∀ i, ∀ᵐ U ∂spatialHaar N,
      (∫ V, (P U V : ℂ) * S.ψ i V ∂spatialHaar N) =
        (exp (-β * S.energy i / 2) : ℂ) * S.ψ i U)
    (hclose : ∀ s : Set (Config N), MeasurableSet s →
      (∫ U, (s.indicator (fun _ => (1:ℝ))) (U 0) *
        ∏ j : ZMod T, Projection.projectedKernel W.kernel (U j) (U (j+1))
          ∂Projection.spatialHaar N T) =
      ∫ U in s, (∫ V, P U V * P V U ∂spatialHaar N) ∂spatialHaar N) :
    HeatDiagonal S β W where
  density U := ∫ V, P U V ^ 2 ∂spatialHaar N
  expansion := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (b.realHalfHeat P hc hi he).expansion
  close := by
    intro s hms
    let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
    have hdi : Continuous fun U => ∫ V, P U V ^ 2 ∂spatialHaar N := by
      simpa only [Measure.restrict_univ] using
        continuous_parametric_integral_of_continuous (μ := spatialHaar N)
          (f := fun U V => P U V ^ 2) (hc.fun_pow 2) isCompact_univ
    have hprod (U V) : P U V * P V U = P U V ^ 2 := by rw [hs V U, sq]
    rw [hclose s hms, withDensity_apply _ hms]
    simp only [hprod]
    symm
    exact ofReal_integral_eq_lintegral_ofReal
      (hdi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
      (ae_of_all _ (fun _ => integral_nonneg (fun _ => sq_nonneg _)))

namespace Parseval
open Projection

/-- Haar inversion is a change of variables in the vertex gauge average. -/
theorem vertex_inv (N : ℕ) [NeZero N] : (vertexHaar N).IsInvInvariant := by
  constructor
  let C : TopologicalSpace.PositiveCompacts (Gauge N) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have : IsProbabilityMeasure (vertexHaar N).inv :=
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance
  exact ((Measure.haarMeasure_eq_iff C (vertexHaar N).inv).mpr measure_univ).symm.trans
    ((Measure.haarMeasure_eq_iff C (vertexHaar N)).mpr measure_univ)

/-- Simultaneous gauge invariance preserves symmetry under projection. -/
theorem projected_symm (P : SlabKernel N)
    (hg : ∀ (g : Gauge N) U V, P (gauge g U) (gauge g V) = P U V)
    (hs : ∀ U V, P U V = P V U) (U V : Config N) :
    projectedKernel P U V = projectedKernel P V U := by
  let : (vertexHaar N).IsInvInvariant := vertex_inv N
  unfold projectedKernel
  rw [← integral_inv_eq_self (fun g => P V (gauge g U)) (vertexHaar N)]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  intro g
  have e : gauge g⁻¹ (gauge g V) = V := by
    funext x i
    simp [Wilson.gauge, ← mul_assoc]
  change P U (gauge g V) = P V (gauge g⁻¹ U)
  rw [hs U, ← hg g⁻¹ (gauge g V) U, e]

/-- A continuous slab kernel remains continuous after projection. -/
theorem projected_continuous (P : SlabKernel N) (hc : Continuous (Function.uncurry P)) :
    Continuous (Function.uncurry (projectedKernel P)) := by
  let f := fun (p : Config N × Config N) (g : Gauge N) => P p.1 (gauge g p.2)
  have hf : Continuous (Function.uncurry f) := by
    have ha : Continuous (fun p : (Config N × Config N) × Gauge N =>
        (p.1.1, gauge p.2 p.1.2)) := by
      unfold Wilson.gauge
      fun_prop
    exact hc.comp ha
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := vertexHaar N) hf isCompact_univ

end Parseval

/-- For a projected half kernel, the symmetry and gauge requirements
follow from the original kernel and the group average. -/
def GaugeBasis.projectedDiagonal {W : SlabLaw N T} (b : GaugeBasis S) (P : SlabKernel N)
    (hc : Continuous (Function.uncurry P))
    (hg : ∀ (g : Gauge N) U V, P (gauge g U) (gauge g V) = P U V)
    (hs : ∀ U V, P U V = P V U)
    (he : ∀ i, ∀ᵐ U ∂spatialHaar N,
      (∫ V, (Projection.projectedKernel P U V : ℂ) * S.ψ i V ∂spatialHaar N) =
        (exp (-β * S.energy i / 2) : ℂ) * S.ψ i U)
    (hclose : ∀ s : Set (Config N), MeasurableSet s →
      (∫ U, (s.indicator (fun _ => (1:ℝ))) (U 0) *
        ∏ j : ZMod T, Projection.projectedKernel W.kernel (U j) (U (j+1))
          ∂Projection.spatialHaar N T) =
      ∫ U in s, (∫ V, Projection.projectedKernel P U V * Projection.projectedKernel P V U
        ∂spatialHaar N) ∂spatialHaar N) :
    HeatDiagonal S β W :=
  b.realDiagonal (Projection.projectedKernel P) (Parseval.projected_continuous P hc)
    (fun U g V => Projection.projectedKernel_gauge P U V g)
    (Parseval.projected_symm P hg hs) he hclose

namespace Parseval

theorem spatial_left (N : ℕ) [NeZero N] : (spatialHaar N).IsMulLeftInvariant := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => linkHaar) :=
    Measure.pi.instIsProbabilityMeasure _
  have : (Measure.pi fun _ : Fin 2 => linkHaar).IsMulLeftInvariant := by infer_instance
  exact Measure.pi.isMulLeftInvariant (fun _ : Vertex N => Measure.pi fun _ : Fin 2 => linkHaar)

theorem spatial_right (N : ℕ) [NeZero N] : (spatialHaar N).IsMulRightInvariant := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  let := spatial_left N
  constructor
  intro R
  let C : TopologicalSpace.PositiveCompacts (Config N) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := (spatialHaar N).map (fun h => h * R)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (measurable_mul_const R).aemeasurable).2 inferInstance
  have : Measure.IsMulLeftInvariant μ := by unfold μ; infer_instance
  exact ((Measure.haarMeasure_eq_iff C μ).mpr measure_univ).symm.trans
    ((Measure.haarMeasure_eq_iff C (spatialHaar N)).mpr measure_univ)

/-- Spatial Haar is invariant under the gauge action, which acts with
fixed left and right factors on every link. -/
theorem gauge_integral (f : Config N → ℂ) (g : Gauge N) :
    (∫ V, f (gauge g V) ∂spatialHaar N) = ∫ V, f V ∂spatialHaar N := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  let := spatial_left N
  let := spatial_right N
  let L : Config N := fun x _ => g x
  let R : Config N := fun x i => (g (x + axis i))⁻¹
  change (∫ V, f (L * V * R) ∂spatialHaar N) = _
  exact (integral_mul_left_eq_self (μ := spatialHaar N) (fun V => f (V * R)) L).trans
    (integral_mul_right_eq_self f R)

open Projection (vertexHaar projectedKernel)

/-- Projection has no effect on the action on a physical eigenstate.
Integrability for Fubini follows from compactness and the L² basis. -/
theorem projected_action (b : GaugeBasis S) (P : SlabKernel N)
    (hc : Continuous (Function.uncurry P)) (i : ℕ) (U : Config N) :
    (∫ V, (projectedKernel P U V : ℂ) * S.ψ i V ∂spatialHaar N) =
      ∫ V, (P U V : ℂ) * S.ψ i V ∂spatialHaar N := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  have hψ : MemLp (S.ψ i) 2 (spatialHaar N) :=
    (memLp_congr_ae (b.representative i)).mp (Lp.memLp _)
  have hfst : Integrable (fun p : Config N × Gauge N => S.ψ i p.1)
      ((spatialHaar N).prod (vertexHaar N)) := by
    simpa only [mul_one] using (hψ.integrable (by norm_num)).mul_prod
      (integrable_const (μ := vertexHaar N) (1 : ℂ))
  let f := fun V g => (P U (gauge g V) : ℂ) * S.ψ i V
  have hf : Integrable (Function.uncurry f) ((spatialHaar N).prod (vertexHaar N)) := by
    have hct : Continuous (fun p : Config N × Gauge N => (P U (gauge p.2 p.1) : ℂ)) := by
      have ha : Continuous (fun p : Config N × Gauge N => (U, gauge p.2 p.1)) := by
        unfold Wilson.gauge
        fun_prop
      exact Complex.continuous_ofReal.comp (hc.comp ha)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hct.continuousOn
    exact hfst.bdd_mul (c := C) hct.aestronglyMeasurable (ae_of_all _ fun p => hC p (Set.mem_univ _))
  have he (g : Gauge N) : (∫ V, f V g ∂spatialHaar N) =
      ∫ V, (P U V : ℂ) * S.ψ i V ∂spatialHaar N := by
    rw [← gauge_integral (fun V => (P U V : ℂ) * S.ψ i V) g]
    apply integral_congr_ae
    filter_upwards [S.physical i g] with V hV
    simp only [f, hV]
  calc
    _ = ∫ V, (∫ g, f V g ∂vertexHaar N) ∂spatialHaar N := by
      simp only [f, integral_mul_const, integral_complex_ofReal, projectedKernel]
    _ = _ := by
      rw [integral_integral_swap hf]
      simp [he]

end Parseval

/-- The analytic inputs for a single lattice. The eigenvalue equations
are for the original half kernel, before the temporal gauge integral.
The cycle identity is the semigroup composition at total time β. -/
structure HeatFactorization (S : SpectralData N) (β : ℝ) (W : SlabLaw N T)
    extends GaugeBasis S where
  half : SlabKernel N
  continuous : Continuous (Function.uncurry half)
  invariant : ∀ (g : Gauge N) U V, half (gauge g U) (gauge g V) = half U V
  symmetric : ∀ U V, half U V = half V U
  eigen : ∀ i, ∀ᵐ U ∂spatialHaar N,
    (∫ V, (half U V : ℂ) * S.ψ i V ∂spatialHaar N) =
      (exp (-β * S.energy i / 2) : ℂ) * S.ψ i U
  cycle : ∀ s : Set (Config N), MeasurableSet s →
    (∫ U, (s.indicator (fun _ => (1:ℝ))) (U 0) *
      ∏ j : ZMod T, Projection.projectedKernel W.kernel (U j) (U (j+1))
        ∂Projection.spatialHaar N T) =
    ∫ U in s, (∫ V, Projection.projectedKernel half U V * Projection.projectedKernel half V U
      ∂spatialHaar N) ∂spatialHaar N

/-- Parseval supplies the expansion field in the physical diagonal. -/
def HeatFactorization.heatDiagonal {W : SlabLaw N T} (h : HeatFactorization S β W) :
    HeatDiagonal S β W := by
  refine h.toGaugeBasis.projectedDiagonal h.half h.continuous h.invariant h.symmetric ?_ h.cycle
  intro i
  filter_upwards [h.eigen i] with U hU
  exact (Parseval.projected_action h.toGaugeBasis h.half h.continuous i U).trans hU

open Filter Topology

/-- Apply the diagonal construction separately at every refinement level.
The constants in the convergence estimate come from the lattice estimates. -/
theorem parseval_P (D : Lattice N T) (γ : List Rectangle) (L : ℝ) (hL : 0 < L)
    (hgrid : L / D.a₀ = (N : ℝ)) (S : ∀ j : ℕ, SpectralData (N * 2^j))
    (heat : ∀ n, HeatFactorization (S n) β (D.laws n)) (E : Estimates (D.family γ) N) :
    let R := thermal D β S γ
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ CauchySeq R ∧
      ∃ v : ℝ, Tendsto R atTop (𝓝 v) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let a := D.a₀ / 2 ^ n
        (∀ m ≥ n, |R n - R m| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ))) ∧
        |R n - v| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ)) :=
  spectral_P D γ L hL hgrid S (fun n => (heat n).heatDiagonal) E

end KS
