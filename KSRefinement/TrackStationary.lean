import KSRefinement.TrackTangent

/-!
# Conservation and the integrated first variation on a solved path

The kinetic term in the action is twice the squared quaternion
velocity. At fixed duration the variation reduces to its two
boundary terms.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

def invariant (s : ℝ) (Q P : Motion N) :=
  kinetic P - (2*s^2) • spatial Q

def principal (s : ℝ) (Q P : Motion N) :=
  2 * mean (kinetic P) + 4*s^2 * mean (spatial Q)

structure Critical (s : ℝ) (Q P : Motion N) : Prop where
  unit : Unit Q
  position : Moves Q P
  velocity : Moves P (acceleration s Q P)

theorem Solves.critical (h : Solves (base U) (base V) s P) :
    Critical s (position (base U) P) P := ⟨h.unit,position_slope _ _,h.slope⟩

theorem Critical.conservation (h : Critical s Q P) : Slope (invariant s Q P) 0 := by
  have hi := h.velocity.square.sub (h.position.magnetic.smul (2*s^2))
  rw [pairing_symm P (acceleration s Q P),projected h.unit (h.unit.tangent h.position),
    smul_smul,smul_neg,mul_neg,neg_smul,sub_self] at hi
  exact hi

theorem Critical.balance (h : Critical s Q P) :
    2*mean (kinetic P) - 4*s^2*mean (spatial Q) =
    2*kinetic P 1 - 4*s^2*spatial Q 1 := by
  have he : mean (invariant s Q P) = invariant s Q P 1 := by
    exact (congrArg mean h.conservation.constant).trans (mean_flat _)
  rw [invariant,map_sub,map_smul,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,smul_eq_mul] at he
  linarith only [he]

theorem Critical.first_variation (h : Critical s Q P) (hk : Moves H R)
    (ht : Tangent Q H) :
    mean (pairing P R) - s^2 * mean (pairing (staple Q) H) =
      pairing P H 1 - pairing P H 0 := by
  have hi := (h.velocity.pair hk).integral 1
  rw [← mean_at,map_add,projected h.unit ht,map_smul,smul_eq_mul] at hi
  linarith only [hi]

theorem Critical.terminal (h : Critical s Q P) (hk : Moves H R)
    (ht : Tangent Q H) (hz : atTime 0 H = 0) :
    mean (pairing P R) - s^2 * mean (pairing (staple Q) H) =
      innerSum (atTime 1 P) (atTime 1 H) := by
  rw [h.first_variation hk ht,pairing_at,pairing_at,hz]
  simp [innerSum]

theorem Critical.duration (h : Critical s Q P) :
    8*s^2*mean (spatial Q) - principal s Q P =
      4*s^2 * spatial Q 1 - 2*kinetic P 1 := by
  unfold principal
  linarith only [h.balance]

end KS.Microscopic.Path
