import KSRefinement.InteractingEnvelope

/-!
# The partition function dominates the squared surviving mass

The projection at the upper end preserves row integrals. Positivity
and the square of a projected half kernel then give a lower bound
without requiring a pointwise lower heat-kernel estimate.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real MeasureTheory Function Set
open Projection (projectedKernel vertexHaar)

variable {N T : ℕ} [NeZero N] [NeZero T] {G a t β : ℝ} {hG : 0 < G}
  (B : Family N hG a)

theorem projected_mean (ht : 0 < t) (U : Config N) :
    (∫ V, projectedKernel (B.k t) U V ∂spatialHaar N) = (B.S t 1 U).re := by
  have h₁ : Continuous (fun p : Config N × Gauge N => Wilson.gauge p.2 p.1) := by
    refine continuous_pi fun x => continuous_pi fun i => ?_
    exact (((continuous_apply x).comp continuous_snd).mul
      ((continuous_apply i).comp ((continuous_apply x).comp continuous_fst))).mul
        ((continuous_apply (x + axis i)).comp continuous_snd).inv
  have hc : Continuous (fun p : Config N × Gauge N => B.k t U (Wilson.gauge p.2 p.1)) :=
    (B.continuous_row t U).comp h₁
  have hi : Integrable (uncurry (fun (V : Config N) (g : Gauge N) =>
      B.k t U (gauge g V))) ((spatialHaar N).prod (vertexHaar N)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (g : Gauge N) :
      (∫ V, B.k t U (gauge g V) ∂spatialHaar N) = ∫ V, B.k t U V ∂spatialHaar N := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,← integral_complex_ofReal]
    exact Parseval.gauge_integral (fun V => (B.k t U V:ℂ)) g
  rw [B.action_real ht]
  refine (integral_integral_swap hi).trans ?_
  simp only [he,ContinuousMap.one_apply,Complex.one_re,mul_one,integral_const,
    Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]

theorem partition_cycle (T : ℕ) [NeZero T] (hb : 0 < β) :
    (slabPartition T (B.k (β/T))).toReal =
      ∫ U, (∫ V, projectedKernel (B.k (β/2)) U V ^ 2 ∂spatialHaar N) ∂spatialHaar N := by
  obtain ⟨S⟩ := spectrum N hG a
  have h := (B.heat.factorization S T hb).cycle univ MeasurableSet.univ
  simp only [indicator_univ,one_mul,Measure.restrict_univ] at h
  refine (Projection.partition_real (B.heat.law T hb)).trans (h.trans ?_)
  refine integral_congr_ae (ae_of_all _ fun U => integral_congr_ae (ae_of_all _ fun V => ?_))
  change projectedKernel (B.k (β/2)) U V * projectedKernel (B.k (β/2)) V U = _
  rw [Parseval.projected_symm _ (B.invariant (half_pos hb)) (B.symmetric (half_pos hb)) V U]
  exact (sq _).symm

theorem mean_square (ht : 0 < t) (U : Config N) :
    (B.S t 1 U).re ^ 2 ≤ ∫ V, projectedKernel (B.k t) U V ^ 2 ∂spatialHaar N := by
  let f := projectedKernel (B.k t) U
  let m := ∫ V, f V ∂spatialHaar N
  have hc : Continuous f := (Parseval.projected_continuous _ (B.continuous_k _)).comp
    (continuous_const.prodMk continuous_id)
  have hi := hc.integrable_of_hasCompactSupport (μ := spatialHaar N)
    (HasCompactSupport.of_compactSpace _)
  have hs := (hc.pow 2).integrable_of_hasCompactSupport (μ := spatialHaar N)
    (HasCompactSupport.of_compactSpace _)
  have h : (∫ V, 2*m * f V - m^2 ∂spatialHaar N) ≤ ∫ V, f V ^ 2 ∂spatialHaar N :=
    integral_mono ((hi.const_mul _).sub (integrable_const _)) hs (fun V => by
      change 2*m*f V - m^2 ≤ f V ^ 2
      nlinarith [sq_nonneg (f V - m)])
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  rw [← B.projected_mean ht]
  change m^2 ≤ ∫ V, f V ^ 2 ∂spatialHaar N
  exact le_trans (show m^2 ≤ 2*m*m-m^2 by linarith) h


theorem partition_subsolution (T : ℕ) [NeZero T] (hb : 0 < β)
    {f g : CF N} {r : ℝ} (hf : Graph G a f g)
    (h : ∀ U, (g U).re ≤ r * (f U).re)
    (h₀ : ∀ U, 0 ≤ (f U).re) (h₁ : ∀ U, (f U).re ≤ 1)
    (hi : ∀ U, (f U).im = 0) :
    exp (-β*r)*‖liftC N f‖^2 ≤ (slabPartition T (B.k (β/T))).toReal := by
  have ht := half_pos hb
  have hc := ((Parseval.projected_continuous _ (B.continuous_k (β/2))).pow 2)
  have hs := hc.integrable_of_hasCompactSupport
    (μ := (spatialHaar N).prod (spatialHaar N)) (HasCompactSupport.of_compactSpace _)
  rw [B.partition_cycle T hb,lift_sq,← integral_const_mul]
  refine integral_mono (((f.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _)
      hs.integral_prod_left (fun U => ?_)
  have hh := (B.subsolution ht.le hf h U).trans
    (B.monotone ht.le (g := 1) h₁ U)
  have he : ‖f U‖ = (f U).re := by
    have hz : ((f U).re:ℂ) = f U := Complex.ext rfl (hi U).symm
    exact (congrArg norm hz).symm.trans (by rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (h₀ _)])
  refine le_trans ?_ (B.mean_square ht U)
  change exp (-β*r)*‖f U‖^2 ≤ _
  rw [he,show -β*r = (2:ℕ) * (-(β/2)*r) by push_cast;ring,Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (h₀ _)) hh 2

end KS.Hamiltonian.Poly.Family
