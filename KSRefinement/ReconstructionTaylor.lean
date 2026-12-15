import KSRefinement.ReconstructionRectangle
import KSRefinement.CubeGerm
import KSRefinement.TaylorBall

/-!
# Uniform Taylor expansion for the physical periods

The polynomial is evaluated on the actual rectangular variables.
The Taylor error on the centered cube and the replacement error
between the two periods are kept separate.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real
open Cover
variable {i : ℕ} {p q : ChartData N T k}

theorem cubeAngles_zero (m i : ℕ) : Q.cubeAngles m i 0 = 0 := by
  have hx : ‖(0:LogField)‖ ≤ Q.P.σ/2/12 := by rw [norm_zero]; exact Q.small_cube.le
  have ht : Q.cubeFree m i 0 = 0 := by
    change Q.solution (cubeInput i 0) (Q.input m (cubeInput i 0) 0) = 0
    rw [Q.input_origin (Q.cube_near i hx)]
    change Q.solution (cubeInput i 0) (Q.cubeCenter m i 0) = 0
    rw [Q.center_origin]
    exact Q.solve_origin i
  rw [cubeAngles,ht]
  exact absolute_origin i k

theorem localAngles_zero (m i : ℕ) : Q.localAngles (N := N) (T := T) m i 0 = 0 := by
  have hs : sampleChart i k 0 = 0 := Prod.ext rfl (map_zero _)
  funext e
  rw [localAngles,map_zero,angleRow,hs,Q.cubeAngles_zero]
  rfl

def firstAngle (N T : ℕ) [NeZero N] [NeZero T] (m i : ℕ) :
    ChartData N T k →L[ℝ] (Source N T k → ℝ) :=
  fderiv ℝ (Q.localAngles m i) 0

def secondAngle (N T : ℕ) [NeZero N] [NeZero T] (m i : ℕ) :
    ChartData N T k →L[ℝ] ChartData N T k →L[ℝ] (Source N T k → ℝ) :=
  fderiv ℝ (fderiv ℝ (Q.localAngles m i)) 0

def linearAngle (m i : ℕ) (p : ChartData N T k) := Q.firstAngle N T m i p

def quadraticAngle (m i : ℕ) (p : ChartData N T k) :=
  (2:ℝ)⁻¹ • Q.secondAngle N T m i p p

structure TaylorControl (s C : ℝ) (a : KernelCost) : Prop where
  radius : 0 < s
  nonneg : 0 ≤ C
  jets : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m i,
    ‖Q.firstAngle N T m i‖ ≤ C ∧ ‖Q.secondAngle N T m i‖ ≤ C
  error : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m i, ∀ p : ChartData N T k,
    ‖p‖ < s → ∀ R, 0 ≤ R → Box.Fits N T R → Box.Fits (i+1) (i+1) R →
      ‖Q.finiteAngles m p - Q.linearAngle m i p - Q.quadraticAngle m i p‖ ≤
        a.size * exp (-a.rate*R) + C * ‖p‖^3

theorem taylor_control (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s C a, Q.TaylorControl s C a := by
  obtain ⟨s,C,hs,hc,h⟩ := Q.local_derivatives hA ha 3
  obtain ⟨t,ht,a,hh⟩ := Q.local_approximation hA ha
  refine ⟨min s t,C,a,lt_min hs ht,hc,?_,?_⟩
  · intro N T _ _ m i
    have hg := h N T m i 0 (by rw [norm_zero]; exact hs)
    exact ⟨hg.fderiv_le.value,hg.fderiv_le.fderiv_le.value⟩
  intro N T _ _ m i p hp R hR hz hy
  obtain ⟨hr,hp'⟩ := lt_min_iff.mp hp
  have hv := hh N T m i p ((norm_fst_le p).trans hp'.le) R hR hz hy
  have hd := ball_cubic (h N T m i) hr
  rw [Q.localAngles_zero,sub_zero] at hd
  rw [show Q.finiteAngles m p - Q.linearAngle m i p - Q.quadraticAngle m i p =
      (Q.finiteAngles m p - Q.localAngles m i p) +
        (Q.localAngles m i p - Q.linearAngle m i p - Q.quadraticAngle m i p) by abel]
  exact (norm_add_le ..).trans (add_le_add hv hd)

end KS.Tile.ShellChart
