import KSRefinement.RealTime.PathAlgebra
import KSRefinement.RealTime.KernelAction

/-!
# Cutting the last heat step of a weighted path into two half steps

The projected transfer kernel is split pointwise, including on the diagonal.
Inserting a multiplier affects only the row variable of the remaining kernel.
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Hamiltonian Function Real
open scoped InnerProductSpace
variable {α : Type} {N : ℕ} [NeZero N] {G a t : ℝ}

/-- The identity holds everywhere by uniqueness of continuous physical rows. -/
theorem StepKernel.half {B : Spectrum N G a} {K L : SlabKernel N}
    (hk : StepKernel B K t) (hl : StepKernel B L (t/2)) :
    K = Kernel.comp (spatialHaar N) L L := by
  let : IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  funext U
  have h : Continuous (fun V : Config N => (U,V)) := continuous_const.prodMk continuous_id
  refine B.gaugeBasis.row_ext (hk.cont.comp h) ((Kernel.continuous_comp hl.cont hl.cont).comp h)
    (hk.invariant U) (fun g V => by simp only [Kernel.comp,hl.invariant]) ?_
  intro i
  have hi := (B.regular i).integrable_of_hasCompactSupport (μ := spatialHaar N)
    (HasCompactSupport.of_compactSpace _)
  simp only [Spectrum.data]
  rw [Kernel.comp_action hl.cont hl.cont hi]
  change applyK K (B.ψ i) U = ∫ V, (L U V : ℂ) * applyK L (B.ψ i) V ∂spatialHaar N
  rw [hk.eigen]
  simp_rw [hl.eigen i,mul_left_comm (L U _ : ℂ) (exp _ : ℂ)]
  rw [integral_const_mul]
  change _ = _ * applyK L (B.ψ i) U
  rw [hl.eigen,← mul_assoc,← Complex.ofReal_mul,← exp_add]
  congr 3
  ring

namespace Arc
variable {X : Type} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℝ) (f : α → X → ℝ)

variable {μ K f} {L : X → X → ℝ}

theorem extend_labels (l : List α) (x y : X) :
    extendKernel μ K f L (l.map some) x y = finalMarks f l x * L x y := by
  induction l with
  | nil => simp [extendKernel,finalMarks]
  | cons a l ih =>
    simp only [List.map_cons,extendKernel,ih,finalMarks,List.prod_cons,mul_assoc]

omit [MeasurableSpace X] in
theorem finalMarks_reverse (l : List α) (x : X) :
    finalMarks f l.reverse x = finalMarks f l x := by
  simp [finalMarks,List.map_reverse]

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [BorelSpace X] [IsProbabilityMeasure μ]

theorem split_terminal (hk : Continuous (uncurry K)) (hl : Continuous (uncurry L))
    (hf : ∀ a, Continuous (f a)) (he : K = Kernel.comp μ L L) (p : Code α) :
    kernel μ K f p = Kernel.comp μ (extendKernel μ K f L p) L := by
  induction p with
  | nil => exact he
  | cons a p ih =>
    cases a with
    | none =>
      change Kernel.comp μ K (kernel μ K f p) = _
      rw [ih,extendKernel,Kernel.assoc hk (extend_cont hk hf hl p) hl]
    | some a =>
      funext x y
      change f a x * kernel μ K f p x y = _
      rw [ih]
      simp only [extendKernel,Kernel.comp,mul_assoc,integral_const_mul]

end Arc
end KS.RealTime
