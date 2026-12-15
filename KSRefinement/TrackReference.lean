import KSRefinement.TrackFree
import KSRefinement.TrackRestrict

/-!
# Identifying the zero-time reference path and controlling the deviation
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {x : Angular N}

def reference (U : Config N) (x : Angular N) : Motion N :=
  fun e => arrow (U e.1 e.2) (colors x e)

theorem reference_bound (U : Config N) (x : Angular N) :
    ‖reference U x‖ ≤ 3*‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [show reference U x e t = tangent (U e.1 e.2) (colors x e) t by rfl,tangent_norm]
  refine (embed_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (e,i)

omit [NeZero N] in
theorem reference_line (U : Config N) (x : Angular N) (e : Link N) :
    position (base U) (reference U x) e = line (U e.1 e.2) (colors x e) := by
  have he := (line_slope (U e.1 e.2) (colors x e)).expansion
  have h₀ (g : SU2) (y : Color) : line g y 0 = g := by
    change geodesic g y 0 = _
    simp [geodesic_eq]
  rw [h₀] at he
  exact he

omit [NeZero N] in
theorem reference_at (U : Config N) (x : Angular N) (t : Time) :
    atTime t (position (base U) (reference U x)) = base (terminal U (t.val • x)) := by
  funext e
  rw [at_time,reference_line]
  exact geodesic_eq _ _ _

omit [NeZero N] in
theorem reference_average (U : Config N) (x : Angular N) :
    average (reference U x) = base (terminal U x) - base U := by
  have hh := reference_at U x 1
  rw [stop,show (1:Time).val = 1 by rfl,one_smul] at hh
  rw [← hh,add_sub_cancel_left]

theorem reference_solves (U : Config N) (hx : ‖x‖ < 1/384) :
    Solves (base U) (base (terminal U x)) 0 (reference U x) := by
  refine ⟨(reference_bound _ _).trans (by linarith),?_⟩
  rw [step,← reference_average]
  funext e
  have hh : Slope (reference U x e) (rhs (base U) 0 (reference U x) e) := by
    apply arrow_slope
    intro t
    rw [rhs,acceleration_at,accel,reference_line,zero_pow (by decide : 2 ≠ 0),zero_smul,sub_zero]
    rfl
  exact hh.recover.symm

theorem quadratic_velocity (U : Config N) (hx : ‖x‖ < 1/384) (hs : |s| < 1/128) :
    ‖speed (base U) (base (terminal U x)) s - reference U x‖ ≤ 256*s^2 :=
  (window hs U hx).solves.free (window hs U hx) (reference_solves U hx)

theorem quadratic_path (U : Config N) (hx : ‖x‖ < 1/384) (hs : |s| < 1/128)
    (t : Time) : ‖atTime t (path (base U) (base (terminal U x)) s) -
      base (terminal U (t.val • x))‖ ≤ 256*s^2*t.val := by
  rw [← reference_at,← map_sub,path,position,position,add_sub_add_left_eq_sub,← map_sub,
    mul_comm (256*s^2)]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg t.property.1 (by positivity))).mpr fun e => ?_
  exact (primitive_le _ t).trans (mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm _ e).trans (quadratic_velocity U hx hs)) t.property.1)

end KS.Microscopic.Path
