import KSRefinement.RealTime.KernelVectors

/-!
# One-step action on physical vectors

All kernels here are projected. Symmetry and the eigenfunction identity
give the action on an arbitrary physical vector with a continuous
representative, by Fubini.
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Hamiltonian Function ComplexConjugate Real
open scoped InnerProductSpace
variable {N : ℕ} [NeZero N] {G a t : ℝ}

def diagonal (B : Spectrum N G a) : Diagonal B.sector ℕ := ⟨B.basis,B.energy⟩

structure StepKernel (B : Spectrum N G a) (K : SlabKernel N) (t : ℝ) : Prop
    extends RowKernel K where
  symm : ∀ U V, K U V = K V U
  eigen : ∀ i U, applyK K (B.ψ i) U = (exp (-t*B.energy i) : ℂ) * B.ψ i U

variable {B : Spectrum N G a} {K : SlabKernel N}

theorem projected_step (B : Spectrum N G a) (P : Heat N G a) (ht : 0 < t) :
    StepKernel B (Projection.projectedKernel (P.kernel t)) t := by
  refine ⟨⟨Parseval.projected_continuous _ (P.continuous _ ht),
    fun _ _ _ => Projection.projectedKernel_gauge _ _ _ _⟩,
    Parseval.projected_symm _ (P.invariant _ ht) (P.symmetric _ ht),fun i U => ?_⟩
  exact (Parseval.projected_action B.gaugeBasis _ (P.continuous _ ht) i U).trans
    (P.action B i U ht)

theorem applyK_swap (hk : Continuous (uncurry K)) (hs : ∀ U V, K U V = K V U)
    {f g : Wave N} (hf : Continuous f) (hg : Continuous g) :
    (∫ U, ⟪g U,applyK K f U⟫_ℂ ∂spatialHaar N) =
      ∫ V, ⟪applyK K g V,f V⟫_ℂ ∂spatialHaar N := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  let F := fun U V => (K U V:ℂ)*f V*conj (g U)
  have hc : Continuous (uncurry F) :=
    ((Complex.continuous_ofReal.comp hk).mul (hf.comp continuous_snd)).mul
      (Complex.continuous_conj.comp (hg.comp continuous_fst))
  have hi := hc.integrable_of_hasCompactSupport
    (μ := (spatialHaar N).prod (spatialHaar N)) (HasCompactSupport.of_compactSpace _)
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · simp only [RCLike.inner_apply,applyK,F,integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun V => ?_
  dsimp only
  rw [RCLike.inner_apply,applyK,← integral_conj,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  simp only [F,map_mul,Complex.conj_ofReal,hs V U]
  ring

theorem StepKernel.acts (h : StepKernel B K t) {x y : B.sector} {f : Wave N}
    (hx : Represents B x f) (hf : Continuous f) (hy : (diagonal B).Acts t x y) :
    Represents B y (applyK K f) := by
  obtain ⟨z,hz⟩ := represents_of_gauge B (applyK_cont h.cont hf) (by
    intro g U
    unfold applyK
    apply integral_congr_ae
    exact ae_of_all _ fun V => by dsimp only; rw [h.symm (gauge g U),h.invariant,h.symm])
  suffices y = z by rwa [this]
  apply (diagonal B).ext
  intro i
  have hi : Represents B (B.basis i) (B.ψ i) := B.representative i
  rw [hy i]
  change phase _ (B.energy i) * ⟪B.basis i,x⟫_ℂ = ⟪B.basis i,z⟫_ℂ
  rw [hi.inner hx,hi.inner hz,applyK_swap h.cont h.symm hf (B.regular i)]
  rw [show phase (t:ℂ) (B.energy i) = (exp (-t*B.energy i) : ℂ) by simp [phase],
    ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun U => by
    simp only [h.eigen,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    ring

end KS.RealTime
