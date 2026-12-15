import KSRefinement.AnchoredSum
import KSRefinement.TiltValues

/-!
# Roots of the coordinate-dependent part of the tilt

The Gram determinant at the base point is independent of the Gaussian
coordinates. Keep it separate. The remaining roots are diagonal matrix
entries, fine Haar factors and inherited rooted densities.
-/
noncomputable section
namespace KS.Flat
open Axial Grid Block Trial Cube Wilson Torus Real Decay
open scoped Classical Matrix

abbrev TiltRoot (N T k : ℕ) :=
  Source N T k ⊕ Fine N T k ⊕ Point (N*2^k) (T*2^k)

variable {N T k : ℕ} [NeZero N] [NeZero T] {θ : ℝ}

def tiltPos (N T k : ℕ) [NeZero N] [NeZero T] : TiltRoot N T k → Center N T :=
  Sum.elim (finePos N T k) (Sum.elim (fun i => finePos N T k (i,0)) (rootPos N T k))

theorem tilt_growth (k : ℕ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N T : ℕ, ∀ [NeZero N] [NeZero T], GrowthAt (tiltPos N T k) θ C := by
  obtain ⟨A,ha,hf⟩ := fine_growth k hθ
  obtain ⟨B,hb,hr⟩ := root_growth k hθ
  refine ⟨A+(A+B),by positivity,?_⟩
  intro N T _ _ z
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine add_le_add (hf N T z) (add_le_add ?_ (hr N T z))
  let F (i : Source N T k) := exp (-θ*dist z (finePos N T k i))
  have hs : (∑ i, F i) ≤ A := hf N T z
  rw [Fintype.sum_prod_type] at hs
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hs
  exact Finset.single_le_sum (f := fun j => F (i,j)) (fun j _ => (exp_pos _).le)
    (Finset.mem_univ 0)

def gramCost (k : ℕ) (B : Bond N T → SU2) :=
  let L := baseMatrix N T k (coarseField B)
  log (L*Lᵀ).det/2

def correctionEntry (k : ℕ) (B : Bond N T → SU2) (z : Source N T k → ℝ) (i : Source N T k) :=
  matrixLog (1+liftMatrix (baseMatrix N T k (coarseField B)) (hardSection N T k (coarseField B))
    (hard N T k (coarseField B)) z) i i

def Radii.localTerm (R : Radii k) (B : Bond N T → SU2) (d : MorseParameters)
    (f : (Source N T k → ℝ) → ℝ) (x : Source N T k → ℝ) (μ : ℝ) (v : Jets)
    (j : ℕ) (a : TiltRoot N T k) (y : Source N T k → ℝ) :=
  let z := hardSolve N T k (coarseField B) d.r y
  Sum.elim (fun i => if j = 0 then morseLogEntry f x (y-x) i + correctionEntry k B z i else 0)
    (Sum.elim (fun i => if j = 0 then -log (haarJac R.d (colors z i)) else 0)
      (fun i => scaledRoot μ 1 (loopJet v (j+1)) (site i) (planted k B d y))) a

def Radii.globalTerm (R : Radii k) (B : Bond N T → SU2) (d : MorseParameters) (u : ℝ)
    (f : (Source N T k → ℝ) → ℝ) (x : Source N T k → ℝ) (μ : ℝ) (v : Jets)
    (j : ℕ) (a : TiltRoot N T k) :=
  R.localTerm B d f x μ v j a ∘ fromMorse d f x ∘ trimBox u

end KS.Flat
