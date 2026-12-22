import KSRefinement.BinaryAverage
import KSRefinement.AverageRemainder
import KSRefinement.BinaryLocal
import KSRefinement.TreeRemainder

/-!
# A finite-amplitude error bound for a binary block

The linear forms of the two connectors cancel exactly in the centered
rule. The norm of the remaining error is quadratic in the maximum chord
of the input links, uniformly over both spatial and temporal sites.
-/
noncomputable section
namespace KS.Binary
open Cover Axial Finset
open Block (weight Offset meanCoord linear_average)

variable {U : Links} {L : ℝ}

def pathCoord (U : Links) (i : Fin 3) (z : Site) (b : Offset) :=
  Cover.path (logs U i ∘ shift (2 • z)) (offset b)

def frameCoord (U : Links) (i : Fin 3) (z : Site) :=
  meanCoord (pathCoord U i z)

theorem connector_error (h : ∀ e, gap (U e) ≤ L) (i : Fin 3) (z : Site) (b : Offset) :
    LinearWord i (connector U z b) (pathCoord U i z b) (3*L) := by
  have hn : NearLinks U (2 • z) 1 L := fun y _ j => h _
  have hl := (gap_nonneg _).trans (h (z,i))
  simpa only [Nat.cast_one,mul_one] using! hn.path hl i (offset_le b)

theorem frame_error (h : ∀ e, gap (U e) ≤ L) (i : Fin 3) (z : Site) :
    LinearWord i (frame U z) (frameCoord U i z) (6*L) := by
  rw [show 6*L = 2*(3*L) by ring]
  exact linear_average (connector_error h i z)

theorem raw_error (h : ∀ e, gap (U e) ≤ L) (i : Fin 3) (e : Edge) :
    LinearWord i (raw U e)
      (frameCoord U i e.1 + 2 * Block.block 2 (logs U i) e - frameCoord U i (step e.1 e.2))
      (16*L) := by
  let a := fun b => logs U i (base e.1 b,e.2)
  let d := fun b => logs U i (step (base e.1 b) e.2,e.2)
  have hw (b) : LinearWord i (words U e b)
      (pathCoord U i e.1 b + a b + d b + -pathCoord U i (step e.1 e.2) b)
      (3*L + L + L + 3*L) :=
    (((connector_error h i _ _).mul (LinearWord.letter i (h _))).mul
      (LinearWord.letter i (h _))).mul (connector_error h i _ _).inv
  have hs := linear_average hw
  rw [← scalar_sum,show 16*L = 2*(3*L + L + L + 3*L) by ring]
  refine hs_of_eq hs ?_
  simp only [frameCoord,meanCoord,a,d,mul_add,mul_neg,sum_add_distrib,sum_neg_distrib]
  abel
where
  hs_of_eq {x y r : ℝ} (hw : LinearWord i (raw U e) x r) (he : x = y) :
      LinearWord i (raw U e) y r := he ▸ hw

theorem centered_error (h : ∀ e, gap (U e) ≤ L) (i : Fin 3) (e : Edge) :
    LinearWord i (centered U e) (2 * Block.block 2 (logs U i) e) (28*L) := by
  have he := ((frame_error h i e.1).inv.mul (raw_error h i e)).mul
    (frame_error h i (step e.1 e.2))
  rw [show 6*L+16*L+6*L = 28*L by ring,
    show -frameCoord U i e.1 + (frameCoord U i e.1 + 2*Block.block 2 (logs U i) e -
      frameCoord U i (step e.1 e.2)) + frameCoord U i (step e.1 e.2) =
      2*Block.block 2 (logs U i) e by abel] at he
  simpa only [centered_raw,Axial.gauge,Pi.inv_apply,inv_inv] using he

end KS.Binary
