import KSRefinement.RouteAccumulation

/-!
# The Gaussian field on every retained physical mesh

All normal vectors are unrestricted. The linear operators use the
incoming microscopic depth and the actual size of each group.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}

abbrev rule (R : Route N T n k) (hA : A.Regular) (j : ℕ) := charts A hA (R.Delta j)
abbrev microDepth (R : Route N T n k) (j : ℕ) := n-(R.L j).i

def normalScale (R : Route N T n k) (ρ : ℝ) (j : ℕ) :
    (R.Axes j → ℝ) →L[ℝ] (R.Axes j → ℝ) :=
  √(R.variance ρ j) • ContinuousLinearMap.id ℝ _

def fresh (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j : ℕ) :
    (R.Axes j → ℝ) →L[ℝ] R.Conn j :=
  R.side j • (R.insertStep j).comp (((R.rule hA j).noiseFirst
    (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i) (R.microDepth j)).comp (R.normalScale ρ j))

def shells (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) :
    R.Inputs →L[ℝ] R.Increments :=
  ContinuousLinearMap.pi fun l => (R.fresh hA ρ l).comp (ContinuousLinearMap.proj l)

def gaussianField (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j : ℕ) :
    R.Inputs →L[ℝ] R.Conn j :=
  (R.accumulate S j).comp (R.shells hA ρ)

theorem gaussian_sum (hA : A.Regular) (ρ : ℝ) (j : ℕ) (x : R.Inputs) :
    R.gaussianField hA ρ j x = ∑ l : Fin R.J, if j ≤ l.val then
      R.propagate S j l (R.fresh hA ρ l (x l)) else 0 :=
  accumulate_apply S j (R.shells hA ρ x)

theorem gaussian_initial (hA : A.Regular) (ρ : ℝ) (x : R.Inputs) :
    R.gaussianField hA ρ R.J x = 0 := accumulate_last S (R.shells hA ρ x)

theorem gaussian_congr (hA : A.Regular) (ρ : ℝ) {x y : R.Inputs}
    (h : ∀ l : Fin R.J, j ≤ l.val → x l = y l) :
    R.gaussianField hA ρ j x = R.gaussianField hA ρ j y :=
  accumulate_congr S (v := R.shells hA ρ x) (w := R.shells hA ρ y)
    fun l hl => congrArg (R.fresh hA ρ l) (h l hl)

theorem gaussian_step (hA : A.Regular) (ρ : ℝ) (hj : j < R.J) (x : R.Inputs) :
    R.gaussianField hA ρ j x =
      R.propagate S j (j+1) (R.gaussianField hA ρ (j+1) x) +
        R.fresh hA ρ j (x ⟨j,hj⟩) :=
  accumulate_step S hj (R.shells hA ρ x)

theorem gaussian_update (hA : A.Regular) (ρ : ℝ) (hj : j < R.J) (x : R.Inputs)
    (z : R.Axes j → ℝ) :
    R.gaussianField hA ρ j (Function.update x ⟨j,hj⟩ z) =
      R.propagate S j (j+1) (R.gaussianField hA ρ (j+1) x) + R.fresh hA ρ j z := by
  rw [gaussian_step hA ρ hj,Function.update_self]
  congr 1
  apply congrArg
  apply gaussian_congr
  intro l hl
  exact Function.update_of_ne (by intro h; subst l; exact Nat.not_succ_le_self j hl) _ _

end KS.Tile.Route
