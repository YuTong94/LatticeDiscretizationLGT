import KSRefinement.BondExchange

/-!
# Exchange inequalities for kernel composition

The first copy may carry an interaction. The second will be free.
An exchange at a common intermediate time cancels under integration.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}

namespace Bond
variable (e : Link N)

theorem integral {f g F H : Config N → ℝ} {c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hF : Continuous F) (hH : Continuous H)
    (h : ∀ U V, f U * g V ≤ c * (F (take e U V) * H (take e V U))) :
    (∫ U, f U ∂spatialHaar N) * (∫ V, g V ∂spatialHaar N) ≤
      c * ((∫ U, F U ∂spatialHaar N) * (∫ V, H V ∂spatialHaar N)) := by
  let m := (spatialHaar N).prod (spatialHaar N)
  let R (x : Config N × Config N) := F x.1 * H x.2
  have hR : Continuous R := (hF.comp continuous_fst).mul (hH.comp continuous_snd)
  have hs : Continuous (swap e) := (take_cont e).prodMk ((take_cont e).comp continuous_swap)
  have he : (∫ x, R (swap e x) ∂m) = ∫ x, R x ∂m := by
    rw [← integral_map (exchange e).measurable.aemeasurable hR.aestronglyMeasurable]
    exact congrArg (fun μ => ∫ x, R x ∂μ) (exchange e).map_eq
  rw [← integral_prod_mul,← integral_prod_mul]
  change _ ≤ c * ∫ x, R x ∂m
  rw [← he,← integral_const_mul]
  exact integral_mono
    (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul (hR.comp hs)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun p => h p.1 p.2)

omit [NeZero N] in
structure Bound (e : Link N) (K L : SlabKernel N) (c : ℝ) : Prop where
  first : Continuous (uncurry K)
  second : Continuous (uncurry L)
  nonneg : ∀ U V, 0 ≤ K U V
  positive : ∀ U V, 0 ≤ L U V
  change : ∀ U V W X, K U V * L W X ≤
    exp c * (K (take e U W) (take e V X) * L (take e W U) (take e X V))

namespace Bound
variable {e} {K L F H : SlabKernel N} {c d : ℝ}

omit [NeZero N] in
theorem flip (h : Bound e K L c) : Bound e (_root_.flip K) (_root_.flip L) c :=
  ⟨h.first.comp continuous_swap,h.second.comp continuous_swap,
    fun U V => h.nonneg V U,fun U V => h.positive V U,fun U V W X => h.change V U X W⟩

theorem comp (h : Bound e K L c) (g : Bound e F H d) :
    Bound e (KS.Kernel.comp (spatialHaar N) K F) (KS.Kernel.comp (spatialHaar N) L H)
      (c+d) := by
  have hc {A B : SlabKernel N} (ha : Continuous (uncurry A)) (hb : Continuous (uncurry B))
      (U V : Config N) : Continuous (fun W => A U W * B W V) :=
    (ha.comp (continuous_const.prodMk continuous_id)).mul
      (hb.comp (continuous_id.prodMk continuous_const))
  refine ⟨KS.Kernel.continuous_comp h.first g.first,KS.Kernel.continuous_comp h.second g.second,
    fun _ _ => integral_nonneg fun _ => mul_nonneg (h.nonneg _ _) (g.nonneg _ _),
    fun _ _ => integral_nonneg fun _ => mul_nonneg (h.positive _ _) (g.positive _ _),?_⟩
  intro U V W X
  refine Bond.integral e (hc h.first g.first U V) (hc h.second g.second W X)
    (hc h.first g.first _ _) (hc h.second g.second _ _) fun Y Z => ?_
  rw [exp_add,mul_mul_mul_comm (K U Y),mul_mul_mul_comm (K (take e U W) _),
    mul_mul_mul_comm (exp c)]
  exact mul_le_mul (h.change U Y W Z) (g.change Y V Z X)
    (mul_nonneg (g.nonneg _ _) (g.positive _ _))
    (mul_nonneg (exp_pos _).le (mul_nonneg (h.nonneg _ _) (h.positive _ _)))

end Bound
end Bond
end KS.Hamiltonian.Poly
