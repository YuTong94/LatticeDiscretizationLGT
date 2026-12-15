import KSRefinement.TrackRotate

/-!
# Gauge covariance of the selected path

Each complementary three-link path has the endpoints of its missing
bond. This proves covariance of the projected force, then uniqueness
selects the transformed solution throughout the open ambient domain.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {p : Data N} {e : Link N} {j : Fin 3} {n : ℕ}
  {F K : Data N → ℝ}
open Hamiltonian

variable (g : Gauge N)

omit [NeZero N] in
theorem spin_staple (P : Motion N) :
    staple (spinMotion g P) = spinMotion g (staple P) := by
  funext e
  apply ContinuousMap.ext
  intro t
  simp only [staple,Pi.add_apply,Pi.mul_apply,Pi.star_apply,Function.comp_apply,
    ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply,
    spinMotion_at,up₁,up₂,up₃,low₁,low₂,low₃,star_swing,map_add,
    add_right_comm e.1 (axis e.2) (axis (across e)),sub_add_cancel,
    add_right_comm (e.1-axis (across e)) (axis e.2) (axis (across e)),swing_mul]

omit [NeZero N] in
theorem spin_accel (s : ℝ) (Q P : Motion N) :
    acceleration s (spinMotion g Q) (spinMotion g P) =
      spinMotion g (acceleration s Q P) := by
  funext e
  apply ContinuousMap.ext
  intro t
  simp only [acceleration,force,projection,spin_staple,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,
    Pi.star_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    ContinuousMap.star_apply,spinMotion_at,star_swing,swing_mul,map_smul,map_sub]

omit [NeZero N] in
theorem spin_step (X Y : Frame N) (s : ℝ) (P : Motion N) :
    step (spinFrame g X) (spinFrame g Y) s (spinMotion g P) =
      spinMotion g (step X Y s P) := by
  rw [step,step,rhs,rhs,spin_position,spin_accel,← map_sub]
  funext e
  apply ContinuousMap.ext
  intro t
  simp only [Pi.add_apply,green_eq,spinMotion,spinTrack_pin,fix_eq,spinFrame_at,spinTrack_at,
    ContinuousMap.add_apply,flat_at,map_add]

theorem Within.spin (hp : Within p) : Within (spinData g p) := by
  rw [spinData_at]
  constructor
  · simpa only [spinFrame_norm] using hp.base
  · simpa only [← map_sub,spinFrame_norm] using hp.endpt
  exact hp.time

theorem Within.spin_run (hp : Within p) : run (spinData g p) = spinMotion g (run p) := by
  have h := Window.solves hp
  refine (Window.solves (hp.spin g)).unique ⟨?_,?_⟩ (hp.spin g)
  · rw [spinMotion_norm]
    exact h.small
  rw [spinData_at]
  change step (spinFrame g p.1) (spinFrame g p.2.1) p.2.2 (spinMotion g (run p)) = _
  rw [spin_step,run,h.equation]

theorem Within.spin_move (hp : Within p) : move (spinData g p) = spinMotion g (move p) := by
  rw [move,hp.spin_run]
  exact spin_position g _ _

theorem Safe.spin (hp : Safe p) : Safe (spinData g p) := by
  refine ⟨hp.domain.spin g,?_⟩
  rw [hp.domain.spin_run,spinMotion_norm]
  exact hp.speed

theorem Within.spin_pull (hp : Within p) (t : Time) :
    pull (spinData g p) t = spinData g (pull p t) := by
  rw [pull_at,pull_at,hp.spin_move]
  rfl

theorem Within.spin_speed (hp : Within p) (t : Time) :
    raySpeed (spinData g p) t = spinData g (raySpeed p t) := by
  rw [raySpeed_at,raySpeed_at,hp.spin_run,spinData_at,spinData_at]
  simp only [map_zero]
  rfl

omit [NeZero N] in
theorem spin_dot (P R : Motion N) (e : Link N) :
    dot (spinMotion g P e) (spinMotion g R e) = dot (P e) (R e) := by
  apply ContinuousMap.ext
  intro t
  rw [dot_eq,dot_eq,spinMotion_at,spinMotion_at,LinearIsometry.inner_map_map]

omit [NeZero N] in
theorem spin_square (P : Motion N) (x : Vertex N) :
    square (spinMotion g P) x = square P x := by
  apply ContinuousMap.ext
  intro t
  simp only [square,face,ContinuousMap.sub_apply,dot_eq,ContinuousMap.mul_apply,
    spinMotion_at,swing_mul,add_right_comm x (axis 1) (axis 0),LinearIsometry.inner_map_map]

end KS.Microscopic.Path
