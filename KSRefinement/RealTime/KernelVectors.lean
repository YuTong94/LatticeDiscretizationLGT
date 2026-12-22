import KSRefinement.RealTime.Physical
import KSRefinement.RealTime.Projected

/-!
# Weighted kernel rows and physical vectors

Use continuous representatives for each column of a half-circle kernel.
Parseval in its terminal variable and summability of the column norms
give the integral of the product of two kernels.
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Hamiltonian Function ComplexConjugate
open scoped InnerProductSpace
variable {N : ℕ} [NeZero N] {G a : ℝ}

def applyK (P : SlabKernel N) (f : Wave N) (U : Config N) :=
  ∫ V, (P U V : ℂ) * f V ∂spatialHaar N

theorem applyK_cont {P : SlabKernel N} (hp : Continuous (uncurry P)) {f : Wave N}
    (hf : Continuous f) : Continuous (applyK P f) := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  have h : Continuous (uncurry (fun U V => (P U V : ℂ) * f V)) :=
    (Complex.continuous_ofReal.comp hp).mul (hf.comp continuous_snd)
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := spatialHaar N) h isCompact_univ

def Represents (B : Spectrum N G a) (v : B.sector) (f : Wave N) : Prop :=
  ∀ᵐ U ∂spatialHaar N, v.val U = f U

variable {B : Spectrum N G a} {v w : B.sector} {f g : Wave N}

theorem represents_of_gauge (B : Spectrum N G a) (hf : Continuous f)
    (hi : ∀ g U, f (gauge g U) = f U) : ∃ v, Represents B v f := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  have hm : MemLp f 2 (spatialHaar N) :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨⟨hm.toLp _,(B.physical _).mpr ⟨f,hm.coeFn_toLp,fun g => ae_of_all _ (hi g)⟩⟩,
    hm.coeFn_toLp⟩

theorem Represents.inner (hv : Represents B v f) (hw : Represents B w g) :
    ⟪v,w⟫_ℂ = ∫ U, ⟪f U,g U⟫_ℂ ∂spatialHaar N := by
  rw [Submodule.coe_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv,hw] with U hu hU
  rw [hu,hU]

theorem Represents.square (h : Represents B v f) :
    (∫ U, ‖f U‖^2 ∂spatialHaar N) = ‖v‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  refine Eq.trans ?_ ((h.inner h).symm.trans ?_)
  · apply integral_congr_ae
    exact ae_of_all _ fun U => by simp [inner_self_eq_norm_sq_to_K]
  rw [inner_self_eq_norm_sq_to_K]
  simp

theorem Represents.scale (h : Represents B v f) (c : ℂ) :
    Represents B (c • v) (fun U => c * f U) := by
  unfold Represents
  rw [Submodule.coe_smul_of_tower]
  filter_upwards [h,Lp.coeFn_smul c v.val] with U hu he
  rw [he,Pi.smul_apply,hu,smul_eq_mul]

theorem Represents.insert (h : Represents B v f) (F : Insertion N) :
    Represents B (F.multiplier B v) (fun U => (F.f U:ℂ)*f U) := by
  filter_upwards [h,F.multiplier_apply B v] with U hu he
  rw [he,hu]

structure RowKernel (P : SlabKernel N) : Prop where
  cont : Continuous (uncurry P)
  invariant : ∀ U g V, P U (gauge g V) = P U V

theorem RowKernel.vector {P : SlabKernel N} (hp : RowKernel P) (B : Spectrum N G a)
    (U : Config N) :
    ∃ v, Represents B v (fun V => (P U V:ℂ)) ∧
      ∀ i, ⟪v,B.basis i⟫_ℂ = applyK P (B.ψ i) U := by
  have hc : Continuous (fun V => (P U V : ℂ)) := Complex.continuous_ofReal.comp
    (hp.cont.comp (show Continuous (fun V => (U,V)) from continuous_const.prodMk continuous_id))
  obtain ⟨v,hv⟩ := represents_of_gauge B hc (fun g V => by rw [hp.invariant])
  refine ⟨v,hv,fun i => ?_⟩
  rw [hv.inner (show Represents B (B.basis i) (B.ψ i) from B.representative i)]
  simp only [applyK,RCLike.inner_apply,Complex.conj_ofReal,mul_comm]

theorem row_parseval {P Q : SlabKernel N} (hp : RowKernel P) (hq : RowKernel Q)
    (B : Spectrum N G a) (U : Config N) :
    (∑' i, ⟪applyK P (B.ψ i) U,applyK Q (B.ψ i) U⟫_ℂ) =
      ((∫ V, P U V * Q U V ∂spatialHaar N : ℝ):ℂ) := by
  obtain ⟨v,hv,hv'⟩ := hp.vector B U
  obtain ⟨w,hw,hw'⟩ := hq.vector B U
  rw [← integral_complex_ofReal]
  refine Eq.trans ?_ ((B.basis.tsum_inner_mul_inner w v).trans
    ((hw.inner hv).trans ?_))
  · apply tsum_congr
    intro i
    rw [RCLike.inner_apply,← hv',← hw',inner_conj_symm]
  simp only [RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul]

structure KernelColumns (B : Spectrum N G a) (P : SlabKernel N) (u : ℕ → B.sector) : Prop
    extends RowKernel P where
  action : ∀ i, Represents B (u i) (applyK P (B.ψ i))
  finite : Summable fun i => ‖u i‖^2

theorem column_pair {P Q : SlabKernel N} {x y : ℕ → B.sector}
    (hp : KernelColumns B P x) (hq : KernelColumns B Q y) :
    (∑' i, ⟪x i,y i⟫_ℂ) = ((∫ U, ∫ V, P U V * Q U V
      ∂spatialHaar N ∂spatialHaar N : ℝ):ℂ) := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  let F := fun i U => ⟪applyK P (B.ψ i) U,applyK Q (B.ψ i) U⟫_ℂ
  have ha (i : ℕ) := applyK_cont hp.cont (B.regular i)
  have hb (i : ℕ) := applyK_cont hq.cont (B.regular i)
  have hf (i : ℕ) : Integrable (F i) (spatialHaar N) :=
    ((ha i).inner (𝕜 := ℂ) (hb i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable fun i => ∫ U, ‖F i U‖ ∂spatialHaar N := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      (hp.finite.add hq.finite)
    intro i
    have h₁ := ((ha i).norm.pow 2).integrable_of_hasCompactSupport
      (μ := spatialHaar N) (HasCompactSupport.of_compactSpace _)
    have h₂ := ((hb i).norm.pow 2).integrable_of_hasCompactSupport
      (μ := spatialHaar N) (HasCompactSupport.of_compactSpace _)
    refine (integral_mono (hf i).norm (h₁.add h₂) ?_).trans ?_
    · intro U
      exact (norm_inner_le_norm _ _).trans (by
        simp only [Pi.add_apply,Pi.pow_apply]
        nlinarith only [sq_nonneg (‖applyK P (B.ψ i) U‖ - ‖applyK Q (B.ψ i) U‖),
          sq_nonneg ‖applyK P (B.ψ i) U‖,sq_nonneg ‖applyK Q (B.ψ i) U‖])
    simpa only [Pi.add_apply,Pi.pow_apply,(hp.action i).square,(hq.action i).square]
      using (integral_add h₁ h₂).le
  rw [← integral_complex_ofReal]
  refine Eq.trans (tsum_congr fun i => (hp.action i).inner (hq.action i))
    ((integral_tsum_of_summable_integral_norm hf hs).trans ?_)
  exact integral_congr_ae (ae_of_all _ (row_parseval hp.toRowKernel hq.toRowKernel B))

end KS.RealTime
