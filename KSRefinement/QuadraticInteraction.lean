import KSRefinement.AssignedSteps
import KSRefinement.LocalRule

/-!
# The interaction retaining only the rooted quadratic coefficient

The Gaussian entry of the trajectory is fixed by the slab geometry.
Zero initial data and zero sources remove every other entry at every
ratio. This defines a second regular physical chart for comparison.
-/
noncomputable section
namespace KS.Block.Schedule
open Iteration Trial Axial
open scoped Classical
variable {S : Schedule} {A : Interaction S} {m : ℕ}

def quadraticOnly (S : Schedule) : Interaction S where
  seed _ _ := 0
  source _ _ _ := 0

theorem quadratic_regular (S : Schedule) : S.quadraticOnly.Regular :=
  fun d _ => Local.fixed S d 0

theorem quadratic_at (A : Interaction S) (m : ℕ) (d : Degree 5) :
    S.quadraticOnly.atRatio m d = if d.Gaussian then A.atRatio m d else 0 := by
  change S.quadraticOnly.first.x d _ _ = if d.Gaussian then A.first.x d _ _ else 0
  by_cases hd : d.Gaussian
  · rw [ite_eq_left hd,S.quadraticOnly.first.gaussian d hd,A.first.gaussian d hd]
  rw [ite_eq_right hd]
  generalize S.depth m = n
  induction n with
  | zero =>
    rw [Inputs.start_eq _ d hd]
    rfl
  | succ n ih =>
    rw [Inputs.step _ d hd,ih,map_zero,zero_add]
    rfl

theorem quadratic_invariant (hc : ColorInvariant S.μ (A.atRatio m)) :
    ColorInvariant S.μ (S.quadraticOnly.atRatio m) := by
  intro d z a U
  rw [quadratic_at A]
  split
  · exact hc d z a U
  have h0 (W : Links) : density S.μ (0 : Rooted.Coeff Cover.Component d.k) z W = 0 := by
    rw [density,series]
    have hz : summand S.μ (0 : Rooted.Coeff Cover.Component d.k) z [] W = fun _ => 0 := by
      funext x
      change (0:ℝ) * _ * _ = 0
      rw [zero_mul,zero_mul]
    rw [hz,tsum_zero]
  rw [h0,h0]

end KS.Block.Schedule
