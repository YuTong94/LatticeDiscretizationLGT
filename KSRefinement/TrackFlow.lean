import KSRefinement.TrackSegment

/-!
# Initial segments and terminal velocities of the short paths
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

omit [NeZero N] in
theorem part_time (u t : Time) (P : Motion N) :
    atTime t (part u P) = atTime (u*t) P := rfl

omit [NeZero N] in
theorem scaled_time (u t : Time) (P : Motion N) :
    atTime t (scaled u P) = u.val • atTime (u*t) P := rfl

theorem Window.path_part (h : Window X Y s) (hv : ‖speed X Y s‖ < 1/128) (u : Time) :
    path X (atTime u (path X Y s)) (u.val*s) = part u (path X Y s) := by
  unfold path
  have he := h.speed_part hv u
  unfold path at he
  rw [he,scaled_position]

theorem Window.composition (h : Window X Y s) (hv : ‖speed X Y s‖ < 1/128) (u t : Time) :
    atTime t (path X (atTime u (path X Y s)) (u.val*s)) = atTime (u*t) (path X Y s) := by
  rw [h.path_part hv,part_time]

theorem Window.final_speed (h : Window X Y s) (hv : ‖speed X Y s‖ < 1/128) (u : Time) :
    atTime 1 (speed X (atTime u (path X Y s)) (u.val*s)) = u.val • atTime u (speed X Y s) := by
  rw [h.speed_part hv,scaled_time,mul_one]

theorem Window.initial_speed (h : Window X Y s) (hv : ‖speed X Y s‖ < 1/128) (u : Time) :
    atTime 0 (speed X (atTime u (path X Y s)) (u.val*s)) = u.val • atTime 0 (speed X Y s) := by
  rw [h.speed_part hv,scaled_time,mul_zero]

end KS.Microscopic.Path
