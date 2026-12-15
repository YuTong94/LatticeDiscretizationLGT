import KSRefinement.RouteRotation

/-!
# Rotation covariance of the bilinear response at all levels

The two normal histories may be distinct, so the result applies to
arbitrary pairs of normal shells in the quadratic field.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}

theorem input_rotate (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (d : Fin 3) (i : Fin R.J) (x : R.Inputs) :
    R.gaussianInput hA ρ i (R.turn d x) =
      dataSpin _ _ _ (halfSpin d) (R.gaussianInput hA ρ i x) := by
  rw [halfSpin_data]
  apply Prod.ext
  · change R.spacing (i.val+1) • R.gaussianField hA ρ (i.val+1) (R.turn d x) =
      rotate d (R.spacing (i.val+1) • R.gaussianField hA ρ (i.val+1) x)
    rw [gaussian_rotate hA hc _ _ i.isLt,rotate_smul]
  exact normalScale_rotate (R := R) (j := i) ρ d (x i)

theorem response_rotate (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (d : Fin 3) (p q : R.Pair j) :
    R.response hA j (dataSpin _ _ _ (halfSpin d) p) (dataSpin _ _ _ (halfSpin d) q) =
      rotate d (R.response hA j p q) := by
  let Q := R.rule hA j
  let m := R.microDepth j
  let f := Q.adjustedSecond (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i) m
  have hh : f (dataSpin _ _ _ (halfSpin d) p) (dataSpin _ _ _ (halfSpin d) q) =
      rotate d (f p q) := by
    unfold f
    rw [Q.adjustedSecond_color hA (charts_adequate A hA _) (hc _),spin_half]
  change (R.side j * (2:ℝ)⁻¹) • R.insertStep j
      (f (dataSpin _ _ _ (halfSpin d) p) (dataSpin _ _ _ (halfSpin d) q)) =
    rotate d ((R.side j * (2:ℝ)⁻¹) • R.insertStep j (f p q))
  rw [hh,insert_rotate,rotate_smul]

theorem source_rotate (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (d : Fin 3) (i : Fin R.J) (x y : R.Inputs) :
    R.quadraticSource hA ρ i (R.turn d x) (R.turn d y) =
      rotate d (R.quadraticSource hA ρ i x y) := by
  change R.response hA i (R.gaussianInput hA ρ i (R.turn d x))
    (R.gaussianInput hA ρ i (R.turn d y)) = _
  rw [input_rotate hA hc,input_rotate hA hc,response_rotate hA hc]
  rfl

theorem quadratic_rotate (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (d : Fin 3) (hj : j ≤ R.J) (x y : R.Inputs) :
    R.quadraticField hA ρ j (R.turn d x) (R.turn d y) =
      rotate d (R.quadraticField hA ρ j x y) := by
  rw [quadratic_sum,quadratic_sum]
  induction hj using Nat.decreasingInduction with
  | self => rw [accumulate_last,accumulate_last,rotate_zero]
  | of_succ j hj ih =>
    rw [accumulate_step S hj,accumulate_step S hj,ih,propagate_rotate,source_rotate hA hc,
      rotate_add]

end KS.Tile.Route
