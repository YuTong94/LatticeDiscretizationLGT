import KSRefinement.TrialSymmetry

/-!
# The residual on the sharp fiber is a polynomial of degree at most four

With the stated color symmetry the average over gauge restoration drops
out. The classical part cancels the singular power of the coupling.
All Jacobian terms contribute to the constant coefficient.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Block Trial Decay Torus Wilson Real Finset
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}
  {t : ℝ} {v : Jets} {B : Bond N T → SU2} {d : MorseParameters}
  {f : (Source N T k → ℝ) → ℝ} {x : Source N T k → ℝ}

def planted (k : ℕ) (B : Bond N T → SU2) (d : MorseParameters) (y : Source N T k → ℝ) :=
  background N T k (coarseField B) (hardSolve N T k (coarseField B) d.r y)

def inherited (k : ℕ) (B : Bond N T → SU2) (d : MorseParameters)
    (μ : ℝ) (w : Jets) (j : ℕ) (y : Source N T k → ℝ) :=
  rootedTotal N T k μ 1 (loopJet w (j+1)) (planted k B d y)

namespace Radii
variable (R : Radii k)

def localTilt (B : Bond N T → SU2) (d : MorseParameters)
    (f : (Source N T k → ℝ) → ℝ) (x : Source N T k → ℝ) (μ : ℝ) (w : Jets)
    (j : ℕ) (y : Source N T k → ℝ) :=
  (if j = 0 then R.jacobianCost B d f x y else 0) + inherited k B d μ w j y

theorem residual_polynomial {μ : ℝ} (ht : 0 < t) (hv : ColorInvariant μ v)
    (he : ∀ y, f y = rootedTotal N T k μ 0 v (planted k B d y) +
      normalEnergy (baseMatrix N T k (coarseField B)) y)
    (x y : Source N T k → ℝ) :
    R.residual B d f x (trialFree N T k μ t v) t y =
      Shell.potential (R.localTilt B d f x μ v) 5 t.toNNReal y := by
  simp only [residual]
  rw [hv.log_tree ht,he y,add_sub_cancel_right]
  have hs : Shell.potential (R.localTilt B d f x μ v) 5 t.toNNReal y =
      R.jacobianCost B d f x y + ∑ j ∈ range 5, t^j * inherited k B d μ v j y := by
    simp only [Shell.potential,localTilt,Real.coe_toNNReal _ ht.le,mul_add,sum_add_distrib,
      mul_ite,mul_zero,sum_ite_eq',mem_range,show 0 < (5:ℕ) from by decide,ite_true,pow_zero,one_mul]
  rw [hs]
  unfold inherited
  rw [← rooted_remainder N T k μ ht]
  unfold planted
  ring

theorem classical_polynomial (A : Interaction S) (m : ℕ) (B : Bond N T → SU2)
    (d : MorseParameters) (ht : 0 < t) (hv : ColorInvariant S.μ (A.atRatio m))
    (x y : Source N T k → ℝ) :
    let f := constrainedEnergy (N := N) (T := T) (k := k) A m 0 (coarseField B) d.r
    R.residual B d f x (trialFree N T k S.μ t (A.atRatio m)) t y =
      Shell.potential (R.localTilt B d f x S.μ (A.atRatio m)) 5 t.toNNReal y :=
  R.residual_polynomial ht hv (fun _ => rfl) x y

end Radii
end KS.Flat
