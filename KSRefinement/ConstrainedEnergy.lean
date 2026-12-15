import KSRefinement.NormalEnergy
import KSRefinement.HardSmooth

/-!
# The constrained energy in the full Gaussian coordinates of the slice

The term involving the normal projection is precisely the exponent
from the auxiliary Gaussian in the disintegration formula.
-/
noncomputable section
namespace KS.Flat
open Axial Block Decay Trial
open scoped Matrix Classical

variable {S : Schedule} {N T k : ℕ} [NeZero N] [NeZero T] {B : Links}
  {δ r g η C t : ℝ} {y : Source N T k → ℝ}

def freeEnergy (A : Interaction S) (m : ℕ) (t : ℝ) (B : Links) :=
  rootedTotal N T k S.μ t (A.atRatio m) ∘ background N T k B

def constrainedEnergy (A : Interaction S) (m : ℕ) (t : ℝ) (B : Links) (r : ℝ)
    (y : Source N T k → ℝ) :=
  (freeEnergy A m t B ∘ hardSolve N T k B r) y +
    normalEnergy (baseMatrix N T k B) y

theorem freeEnergy_one (A : Interaction S) (m : ℕ) (t : ℝ) :
    (freeEnergy A m t 1 : (Source N T k → ℝ) → ℝ) = trialEnergy A m t :=
  (funext (rooted_eq A m)).symm

theorem freeEnergy_smooth (A : Interaction S) (hA : A.Regular) (m n : ℕ) (ht : |t| ≤ 1)
    (B : Links) {z : Source N T k → ℝ} (hz : ‖z‖ < 1/3) :
    ContDiffAt ℝ n (freeEnergy A m t B) z := by
  obtain ⟨_,_,hv⟩ := A.initial hA
  obtain ⟨_,_,he⟩ := local_derivatives S.positive n
  exact (he N T k B (hv m) ht z hz).1

namespace HardChart
variable (h : HardChart N T k B r g η C)
include h

theorem energy_smooth (A : Interaction S) (hA : A.Regular) (m n : ℕ) (ht : |t| ≤ 1)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) (hz : ‖hardSolve N T k B r y‖ < 1/3) :
    ContDiffAt ℝ n (constrainedEnergy A m t B r) y :=
  ((freeEnergy_smooth A hA m n ht B hz).comp y ((h.derivative hb hd hs).2 n)).add
    (normalEnergy_smooth _ n).contDiffAt

theorem energy_hessian (A : Interaction S) (hA : A.Regular) (m : ℕ) (ht : |t| ≤ 1)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) (hz : ‖hardSolve N T k B r y‖ < 1/3) :
    let z := hardSolve N T k B r y
    let D := solutionMatrix N T k B r y
    let P := flatProjection (baseMatrix N T k B)
    let f := (freeEnergy A m t B : (Source N T k → ℝ) → ℝ)
    hessian (constrainedEnergy A m t B r) y = Dᵀ * hessian f z * D +
      Matrix.of (fun i j => fderiv ℝ f z
        (fderiv ℝ (fderiv ℝ (hardSolve N T k B r)) y (unit i) (unit j))) + Pᵀ * P := by
  obtain ⟨he,hs'⟩ := h.derivative hb hd hs
  have hf := freeEnergy_smooth A hA m 2 ht B hz
  have hg := hs' 2
  have hu : jacobian (hardSolve N T k B r) y = solutionMatrix N T k B r y := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [jacobian_apply,he.fderiv]
    rfl
  dsimp only
  unfold constrainedEnergy
  rw [hessian_add (hf.comp y hg) (normalEnergy_smooth _ 2).contDiffAt,
    normalEnergy_hessian,hessian_comp hf hg,hu]

end HardChart
end KS.Flat
