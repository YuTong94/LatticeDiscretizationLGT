import KSRefinement.SliceLaw

/-!
# Field-independent normalization and the residual logarithm

Keep the full Haar density in the perturbation. The constants removed
are the density of the output chart at zero and the ratio of the two
Gaussian prefactors.
-/
noncomputable section
namespace KS.Flat
open Cube Wilson Grid Torus Decay Real
open scoped Classical ENNReal NNReal

theorem slice_exponent {a g s h j v m : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hs : 0 < s) (hh : 0 < h)
    (hj : 0 < j) (hv : 0 < v) (hm : 0 < m) (F E n t : ℝ) :
    ENNReal.ofReal (exp (E/t-(log a + log g - log s))) * ENNReal.ofReal a *
        (ENNReal.ofReal (g * exp (-n/t) * h) * ENNReal.ofReal (j * v)) =
      ENNReal.ofReal (s * exp (-(F-E)/t) * m) *
        ENNReal.ofReal (exp (-(log m - log h - log j - (log v + (F-n)/t)))) := by
  rw [← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (show 0 ≤ g * exp (-n/t) * h by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ exp _ * a from mul_nonneg (exp_pos _).le ha.le),
    ← ENNReal.ofReal_mul (show 0 ≤ s * exp (-(F-E)/t) * m by positivity)]
  congr 1
  apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity)) (by
    exact Set.mem_Ioi.mpr (by positivity))
  simp (disch := positivity) only [log_mul,log_exp]
  ring

set_option synthInstance.maxSize 1024
variable {N T k : ℕ} [NeZero N] [NeZero T]
namespace Radii
variable (R : Radii k)

def normalization (N T : ℕ) [NeZero N] [NeZero T] (t : ℝ) :=
  log (linkScale R.d ^ Fintype.card (Bond N T))⁻¹ +
    log (gaussianPrefactor (Target N T) t.toNNReal) -
    log (gaussianPrefactor (Source N T k) t.toNNReal)

def jacobianCost (B : Bond N T → SU2) (d : MorseParameters)
    (f : (Source N T k → ℝ) → ℝ) (x y : Source N T k → ℝ) :=
  let z := hardSolve N T k (coarseField B) d.r y
  log (morseDet f x (y-x)) - log (hardWeight N T k (coarseField B) z) -
    log (arrayJac R.d z)

def residual (B : Bond N T → SU2) (d : MorseParameters)
    (f : (Source N T k → ℝ) → ℝ) (x : Source N T k → ℝ)
    (V : (Fine N T k → SU2) → ℝ) (t : ℝ) (y : Source N T k → ℝ) :=
  let z := hardSolve N T k (coarseField B) d.r y
  R.jacobianCost B d f x y - (log (V (linksAt (freeReference k B) z)) +
    (f y - normalEnergy (baseMatrix N T k (coarseField B)) y)/t)

end Radii
end KS.Flat
