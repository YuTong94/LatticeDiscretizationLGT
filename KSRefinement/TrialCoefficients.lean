import KSRefinement.TrialAction

/-!
# Identifying the coefficients in the common-grid trial densities

Changing the grouping factor from a real cast of a natural power to a
real power does not change the coefficient spaces, trajectories, or
norms. The two exponents on the final grid are exactly n-i and m-i.
-/

noncomputable section
namespace KS
open Iteration Block

namespace Iteration.ComparisonData
variable {s t : ℝ} (H : ComparisonData (ℕ × ℕ) 5 s (1/8)) (h : s = t)

def rebase (H : ComparisonData (ℕ × ℕ) 5 s (1/8)) (h : s = t) : ComparisonData (ℕ × ℕ) 5 t (1/8) := by
  rw [← h]
  exact H

def back (d : Degree 5) : (H.rebase h).E d → H.E d := by
  subst t
  exact id

theorem back_sub (d : Degree 5) (v w : (H.rebase h).E d) :
    ‖H.back h d v - H.back h d w‖ = ‖v-w‖ := by subst t; rfl

theorem back_x (d : Degree 5) (r : ℕ × ℕ) (m : ℕ) :
    H.back h d ((H.rebase h).x d r m) = H.x d r m := by subst t; rfl

theorem back_y (d : Degree 5) (r : ℕ × ℕ) (m : ℕ) :
    H.back h d ((H.rebase h).y d r m) = H.y d r m := by subst t; rfl

end Iteration.ComparisonData

namespace Block.Interaction
variable {S : Schedule} (A : Interaction S) (h : A.Regular)
  {P : Parameters} (hk : S.k = P.k)

def decode (v : ∀ d, (A.coefficients h hk).E d) : Jets :=
  fun d => (A.common.pair (A.common_bounds h)).comparison.back (A.scale_eq h hk) d (v d)

theorem decode_sub (v w : ∀ d, (A.coefficients h hk).E d) (d : Degree 5) :
    ‖A.decode h hk v d - A.decode h hk w d‖ = ‖v d - w d‖ :=
  (A.common.pair (A.common_bounds h)).comparison.back_sub (A.scale_eq h hk) d (v d) (w d)

theorem decode_left {n i l : ℕ} (m : ℕ) (hl : n = i + P.k * l) :
    A.decode h hk (fun d => (A.coefficients h hk).x d (n,m) l) = A.atRatio (n-i) := by
  funext d
  refine ((A.common.pair (A.common_bounds h)).comparison.back_x
    (A.scale_eq h hk) d (n,m) l).trans ?_
  change A.common.x d ((n,m),false) l = _
  rw [A.unique_path,Schedule.stage,logRatio,hk,hl]
  simp

theorem decode_right {n m i l : ℕ} (hm : n ≤ m) (hl : n = i + P.k * l) :
    A.decode h hk (fun d => (A.coefficients h hk).y d (n,m) l) = A.atRatio (m-i) := by
  funext d
  refine ((A.common.pair (A.common_bounds h)).comparison.back_y
    (A.scale_eq h hk) d (n,m) l).trans ?_
  change A.common.x d ((n,m),true) l = _
  rw [A.unique_path]
  have he : S.stage ((n,m),true) l = m-i := by
    simp only [Schedule.stage,logRatio,ite_true,hk]
    omega
  rw [he]

end Block.Interaction
end KS
