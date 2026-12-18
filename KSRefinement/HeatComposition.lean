import KSRefinement.Physical

/-!
# Closing the physical heat cycle at arbitrary time counts

For continuous projected kernels, equality on a physical Hilbert basis
determines each row. In particular the diagonal is determined as well.
This step uses full support of spatial Haar measure, since equality of
kernels almost everywhere on the product would lose the diagonal.
-/

noncomputable section
namespace KS
open Wilson MeasureTheory Real ComplexConjugate
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N] {S : SpectralData N}

/-- A continuous physical row is determined everywhere by its coefficients. -/
theorem GaugeBasis.row_ext (b : GaugeBasis S) {P Q : Config N → ℝ}
    (hp : Continuous P) (hq : Continuous Q)
    (ip : ∀ g V, P (gauge g V) = P V) (iq : ∀ g V, Q (gauge g V) = Q V)
    (he : ∀ i, (∫ V, (P V : ℂ) * S.ψ i V ∂spatialHaar N) =
      ∫ V, (Q V : ℂ) * S.ψ i V ∂spatialHaar N) : P = Q := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  let := Parseval.spatial_left N
  let : (spatialHaar N).IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ
      (by rw [measure_univ]; exact one_ne_zero)
  let f := fun V => (P V : ℂ) - (Q V : ℂ)
  have hc : Continuous f :=
    (Complex.continuous_ofReal.comp hp).sub (Complex.continuous_ofReal.comp hq)
  have hf : MemLp f 2 (spatialHaar N) :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let v : SpatialL2 N := hf.toLp f
  have hv : ∀ᵐ V ∂spatialHaar N, v V = f V := hf.coeFn_toLp
  have hm : v ∈ b.sector :=
    (b.physical v).mpr ⟨f, hv, fun g => ae_of_all _ fun V => by simp only [f,ip,iq]⟩
  let x : b.sector := ⟨v,hm⟩
  have hz (i : ℕ) : ⟪x, b.basis i⟫_ℂ = 0 := by
    have hψ : MemLp (S.ψ i) 2 (spatialHaar N) :=
      (memLp_congr_ae (b.representative i)).mp (Lp.memLp _)
    have hi (K : Config N → ℝ) (hK : Continuous K) :
        Integrable (fun V => (K V : ℂ) * S.ψ i V) (spatialHaar N) := by
      have h := Complex.continuous_ofReal.comp hK
      obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
      exact (hψ.integrable (by norm_num)).bdd_mul (c := C) h.aestronglyMeasurable
        (ae_of_all _ fun V => hC V (Set.mem_univ _))
    rw [Submodule.coe_inner, L2.inner_def]
    refine Eq.trans (b := ∫ V, (P V : ℂ) * S.ψ i V - (Q V : ℂ) * S.ψ i V ∂spatialHaar N) ?_ ?_
    · refine integral_congr_ae ?_
      filter_upwards [hv, b.representative i] with V hV hiV
      change ⟪v V, (b.basis i : SpatialL2 N) V⟫_ℂ = _
      rw [RCLike.inner_apply, hV, hiV]
      simp only [f, map_sub, Complex.conj_ofReal, sub_mul, mul_comm]
    · rw [integral_sub (hi _ hp) (hi _ hq), he, sub_self]
  have hx := Parseval.squares b.basis x
  simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hx
  have hx0 : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hx.unique hasSum_zero))
  have hv0 : v = 0 := congrArg Subtype.val hx0
  have hf0 : f = 0 := by
    apply (Continuous.ae_eq_iff_eq (spatialHaar N) hc continuous_zero).mp
    rw [hv0] at hv
    exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hv) (Lp.coeFn_zero _ _ _)
  funext U
  exact Complex.ofReal_injective (sub_eq_zero.mp (congrFun hf0 U))

namespace Hamiltonian.Heat
open Projection (projectedKernel)

variable {G a β : ℝ} (K : Heat N G a) (B : Spectrum N G a)

/-- The projected T-fold product acts at total inverse temperature β. -/
theorem full_action (T : ℕ) [NeZero T] (hβ : 0 < β) (i : ℕ) :
    ∀ᵐ U ∂spatialHaar N,
      (∫ V, (Kernel.power (spatialHaar N) (projectedKernel (K.kernel (β/T))) T U V : ℂ) *
        B.ψ i V ∂spatialHaar N) = (exp (-β * B.energy i) : ℂ) * B.ψ i U := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  have hT : (0:ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hc := K.continuous _ (div_pos hβ hT)
  have he : ∀ᵐ U ∂spatialHaar N,
      (∫ V, (projectedKernel (K.kernel (β/T)) U V : ℂ) * B.ψ i V ∂spatialHaar N) =
        (exp (-(β/T) * B.energy i) : ℂ) * B.ψ i U :=
    ae_of_all _ fun U => (Parseval.projected_action B.gaugeBasis _ hc i U).trans
      (K.action B i U (div_pos hβ hT))
  have hi : Integrable (B.ψ i) (spatialHaar N) :=
    (B.regular i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (T:ℝ) * (-(β/T) * B.energy i) = -β * B.energy i := by field_simp
  simpa only [← Complex.ofReal_pow, ← Real.exp_natCast_mul, e] using
    Kernel.power_action (Parseval.projected_continuous _ hc) hi he (NeZero.pos T)

include B in
/-- The equality is simultaneous in the second endpoint. -/
theorem split (T : ℕ) [NeZero T] (hβ : 0 < β) :
    ∀ᵐ U ∂spatialHaar N,
      Kernel.power (spatialHaar N) (projectedKernel (K.kernel (β/T))) T U =
      Kernel.power (spatialHaar N) (projectedKernel (K.kernel (β/2))) 2 U := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  have row (m : ℕ) [NeZero m] (U : Config N) :
      Continuous (Kernel.power (spatialHaar N) (projectedKernel (K.kernel (β/m))) m U) ∧
      ∀ g V, Kernel.power (spatialHaar N) (projectedKernel (K.kernel (β/m))) m U (gauge g V) =
        Kernel.power (spatialHaar N) (projectedKernel (K.kernel (β/m))) m U V := by
    have hc := K.continuous _ (div_pos hβ (Nat.cast_pos.mpr (NeZero.pos m)))
    refine ⟨(Kernel.continuous_power (μ := spatialHaar N)
      (Parseval.projected_continuous _ hc) m).comp
        (show Continuous (fun V : Config N => (U,V)) from continuous_const.prodMk continuous_id), ?_⟩
    intro g V
    have hp (k : ℕ) : Kernel.power (spatialHaar N) (projectedKernel (K.kernel (β/m))) k U
        (gauge g V) = Kernel.power (spatialHaar N) (projectedKernel (K.kernel (β/m))) k U V := by
      match k with
      | 0 => rfl
      | 1 => exact Projection.projectedKernel_gauge _ _ _ _
      | k+2 => simp only [Kernel.power, Kernel.comp, Projection.projectedKernel_gauge]
    exact hp m
  have h₂ := ae_all_iff.mpr (K.full_action B 2 hβ)
  norm_num only [Nat.cast_ofNat] at h₂
  filter_upwards [ae_all_iff.mpr (K.full_action B T hβ), h₂] with U hU hV
  have r := row 2 U
  norm_num only [Nat.cast_ofNat] at r
  exact B.gaugeBasis.row_ext (row T U).1 r.1 (row T U).2 r.2 fun i => (hU i).trans (hV i).symm

/-- Both fields of the former heat-factorization assumption now follow from
the generator, the physical eigenbasis and the finite product Haar law. -/
def factorization (T : ℕ) [NeZero T] (hβ : 0 < β) :
    HeatFactorization B.data β (K.law T hβ) := by
  letI : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  letI := Parseval.spatial_left N
  letI := Parseval.spatial_right N
  have ht : 0 < β/2 := by positivity
  refine ⟨B.gaugeBasis, K.kernel (β/2), K.continuous _ ht, K.invariant _ ht,
    K.symmetric _ ht, ?_, ?_⟩
  · intro i
    refine ae_of_all _ fun U => ?_
    simpa only [Spectrum.data, show -(β/2) * B.energy i = -β * B.energy i / 2 by ring]
      using K.action B i U ht
  · intro s hms
    let F : Config N → ℝ := s.indicator (fun _ => 1)
    have hf : Measurable F := measurable_const.indicator hms
    have hb : ∀ x, |F x| ≤ 1 := by
      intro x
      by_cases h : x ∈ s <;> simp [F,h]
    have hc := K.continuous _ (div_pos hβ (Nat.cast_pos.mpr (NeZero.pos T)))
    refine (Kernel.cycle (μ := spatialHaar N) T
      (Parseval.projected_continuous _ hc) hf hb).trans ?_
    rw [← integral_indicator hms]
    refine integral_congr_ae ?_
    filter_upwards [K.split B T hβ] with U hU
    rw [hU]
    by_cases h : U ∈ s <;> simp [F,h,Kernel.power,Kernel.comp]

end Hamiltonian.Heat
end KS
