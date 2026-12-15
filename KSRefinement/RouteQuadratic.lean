import KSRefinement.RouteGaussian
import KSRefinement.AdjustedCentering

/-!
# Quadratic response of the retained hierarchy

Only the Gaussian background and the current unrestricted draw enter
the joint input. The correction and its accumulated effect are
bilinear maps of the full vector of normal variables.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}

def gaussianInput (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (i : Fin R.J) :
    R.Inputs →L[ℝ] R.Pair i :=
  (R.spacing (i.val+1) • R.gaussianField hA ρ (i.val+1)).prod
    ((R.normalScale ρ i).comp (ContinuousLinearMap.proj i))

def response (R : Route N T n k) (hA : A.Regular) (j : ℕ) :
    R.Pair j →L[ℝ] R.Pair j →L[ℝ] R.Conn j :=
  ((R.side j * (2:ℝ)⁻¹) • ContinuousLinearMap.compL ℝ _ _ _ (R.insertStep j)).comp
    ((R.rule hA j).adjustedSecond (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i) (R.microDepth j))

theorem response_self (hA : A.Regular) (j : ℕ) (p : R.Pair j) :
    R.response hA j p p =
      R.side j • R.insertStep j ((R.rule hA j).adjustedQuadratic (R.microDepth j) p) := by
  rw [adjustedQuadratic,map_smul,smul_smul]
  rfl

def quadraticSource (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (i : Fin R.J) :
    R.Inputs →L[ℝ] R.Inputs →L[ℝ] R.Conn i :=
  (R.response hA i).bilinearComp (R.gaussianInput hA ρ i) (R.gaussianInput hA ρ i)

def quadraticField (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j : ℕ) :
    R.Inputs →L[ℝ] R.Inputs →L[ℝ] R.Conn j :=
  ∑ i : Fin R.J, if j ≤ i.val then
    (ContinuousLinearMap.compL ℝ _ _ _ (R.propagate S j i)).comp (R.quadraticSource hA ρ i)
    else 0

theorem quadratic_sum (hA : A.Regular) (ρ : ℝ) (j : ℕ) (x y : R.Inputs) :
    R.quadraticField hA ρ j x y =
      R.accumulate S j (fun i => R.quadraticSource hA ρ i x y) := by
  rw [quadraticField,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,accumulate_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> rfl

theorem quadratic_initial (hA : A.Regular) (ρ : ℝ) (x y : R.Inputs) :
    R.quadraticField hA ρ R.J x y = 0 := by rw [quadratic_sum,accumulate_last]

theorem input_congr (hA : A.Regular) (ρ : ℝ) {i : Fin R.J} {x y : R.Inputs}
    (h : ∀ l : Fin R.J, i.val ≤ l.val → x l = y l) :
    R.gaussianInput hA ρ i x = R.gaussianInput hA ρ i y := by
  have ht := gaussian_congr hA ρ (j := i.val+1) (R := R) (x := x) (y := y)
    (fun l hl => h l (Nat.le_of_succ_le hl))
  simp only [gaussianInput,ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,ht,h i le_rfl]

theorem quadratic_congr (hA : A.Regular) (ρ : ℝ) {x y : R.Inputs}
    (h : ∀ l : Fin R.J, j ≤ l.val → x l = y l) :
    R.quadraticField hA ρ j x x = R.quadraticField hA ρ j y y := by
  rw [quadratic_sum,quadratic_sum]
  refine accumulate_congr _ fun i hi => ?_
  have he := input_congr hA ρ (i := i) (x := x) (y := y)
    (fun l hl => h l (hi.trans hl))
  simp only [quadraticSource,ContinuousLinearMap.bilinearComp_apply,he]

theorem quadratic_step (hA : A.Regular) (ρ : ℝ) (hj : j < R.J) (x : R.Inputs) :
    R.quadraticField hA ρ j x x =
      R.propagate S j (j+1) (R.quadraticField hA ρ (j+1) x x) +
        R.quadraticSource hA ρ ⟨j,hj⟩ x x := by
  rw [quadratic_sum,quadratic_sum,accumulate_step S hj]

end KS.Tile.Route
