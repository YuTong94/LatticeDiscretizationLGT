import KSRefinement.EnergyMinimum

/-!
# The minimum, the actual level solution and the energy identity (8)
-/
noncomputable section
namespace KS.Flat
open Decay Axial Block Metric
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}
  {B : Links} {A : Interaction S} {m : ℕ} {x : Source N T k → ℝ}
  {t δ d r θ U V D M b a c η W C L g μ : ℝ}

def morseMatrix (f : (I → ℝ) → ℝ) (x v : I → ℝ) :=
  morseAverage (fun u : ℝ => hessian f (x + u • v))

structure EnergyWell (N T k : ℕ) [NeZero N] [NeZero T] (B : Links)
    (f : (Source N T k → ℝ) → ℝ) (r C δ a b L η W U : ℝ) (x : Source N T k → ℝ) : Prop where
  minimum : InteriorMinimum f a b (L*δ) x
  kernel : flatProjection (baseMatrix N T k B) *ᵥ x = 0
  solve : ∀ y, ‖y‖ ≤ 2*a → HardSolution B r C δ (y : Source N T k → ℝ)
  smooth : ∀ y, ‖y‖ ≤ 2*a → ∀ n : ℕ, ContDiffAt ℝ n f y
  point : ∀ y, ‖y‖ ≤ 2*a → fineFunctions N T k η W b U (hessian f y)
  average : ∀ v, ‖v‖ ≤ a → fineFunctions N T k η W b U (morseMatrix f x v)
  energy : ∀ v, ‖v‖ ≤ a → f (x+v) - f x = quad (morseMatrix f x v) v / 2

namespace EnergyWell
variable {f : (Source N T k → ℝ) → ℝ}
  (h : EnergyWell N T k B f r C δ a b L η W U x)
include h

theorem free_size (hc : 0 ≤ C) :
    ‖hardSolve N T k B r x‖ ≤ 2*C*(L+originCost k)*δ := by
  have hx := h.minimum.interior
  have hs := h.solve x (by linarith [norm_nonneg x])
  exact hs.size.trans ((mul_le_mul_of_nonneg_left (add_le_add_right
    h.minimum.size (originCost k*δ)) (mul_nonneg zero_le_two hc)).trans_eq (by ring))

theorem morse (v : Source N T k → ℝ) (hv : ‖v‖ ≤ a) :
    ∃ (S T' : Matrix (Source N T k) (Source N T k) ℝ),
      S.PosDef ∧ S*S = morseMatrix f x v ∧ S*T' = 1 ∧ T'*S = 1 ∧
      ExpRows (finePos N T k) (finePos N T k) η (W/Real.sqrt (b/2)) T' ∧
      ExpRows (finePos N T k) (finePos N T k) η (U*(W/Real.sqrt (b/2))) S ∧
      f (x+v) - f x = mass (S *ᵥ v) / 2 := by
  letI := fineMetric N T k
  have ha : Functions η W b U (morseMatrix f x v) := h.average v hv
  obtain ⟨S,T',_,_,hs,hss,hst,hts,ht,hr,_⟩ := ha.2.2.2
  exact ⟨S,T',hs,hss,hst,hts,ht,hr,by rw [h.energy v hv,← hss,mass_square hs]⟩

end EnergyWell

theorem MinimumScale.well (h : MinimumScale k d θ U V D M b a c η W)
    (he : EnergyBounds N T k B A m t δ r d θ U V D M)
    (hA : A.Regular) (ht : |t| ≤ 1) (hδ : δ ≤ c)
    (hc : HardChart N T k B r g μ C) (hr : EnergyRadius k r C d (1/3))
    (hd : 0 ≤ δ) (hB : Axial.Regular δ B)
    (hf : Gap b (referenceHessian N T k B (freeEnergy A m t B))) :
    ∃ x, EnergyWell N T k B (constrainedEnergy A m t B r) r C δ a (b/4)
        (2*(W/(b/4/2))*M) η W (U+b/4) x := by
  obtain ⟨x,hx,hk⟩ := h.minimize he hA ht hδ hf
  have hs (y : Source N T k → ℝ) (hy : ‖y‖ ≤ 2*a) := he.regular y (hy.trans h.inside.le)
  refine ⟨x,hx,hk,?_,hs,fun _ hy => h.at_point he hA ht hδ hf hy,
    fun _ hv => h.averaged he hA ht hδ hf hx.interior.le hv,?_⟩
  · intro y hy
    exact hc.solution hB hd (hr.inside hc hB hd (hδ.trans h.level) (hy.trans h.inside.le)).1
  intro v hv
  letI := fineMetric N T k
  let f := (constrainedEnergy A m t B r : (Source N T k → ℝ) → ℝ)
  exact morse_on_segment f (gradVec f) (hessian f)
    (fun y hy => gradient_pairing (hs y (mem_closedBall_zero_iff.mp hy) 2))
    (fun y hy => gradVec_derivative (hs y (mem_closedBall_zero_iff.mp hy) 2))
    (h.segment he hx.interior.le hv) hx.interior.le hv hx.stationary

end KS.Flat
