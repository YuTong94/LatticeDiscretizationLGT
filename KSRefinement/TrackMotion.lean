import KSRefinement.TrackIntegral

/-!
# Quaternion paths in the product supremum norm

The free part is specified by its two endpoints. The primitive of
the pinned acceleration changes neither endpoint.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

abbrev Quat := Quaternion ℝ
abbrev Motion (N : ℕ) := Link N → Track Quat
abbrev Frame (N : ℕ) := Link N → Quat

variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

def base (U : Config N) : Frame N := fun e => U e.1 e.2

theorem base_le (U : Config N) : ‖base U‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => (Axial.unit_norm _).le

def liftCLM {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    (Link N → E) →L[ℝ] (Link N → F) :=
  ContinuousLinearMap.pi fun e => L.comp (ContinuousLinearMap.proj e)

def fix : Frame N →L[ℝ] Motion N := liftCLM flat

def atTime (t : Time) : Motion N →L[ℝ] Frame N := liftCLM (ContinuousMap.evalCLM ℝ t)

def integral : Motion N →L[ℝ] Motion N := liftCLM J

def average : Motion N →L[ℝ] Frame N := liftCLM mean

def green : Motion N →L[ℝ] Motion N := liftCLM pin

omit [NeZero N] in
theorem fix_eq (X : Frame N) (e : Link N) : fix X e = flat (X e) := rfl

omit [NeZero N] in
@[simp] theorem at_time (P : Motion N) (e : Link N) (t : Time) : atTime t P e = P e t := rfl

omit [NeZero N] in
@[simp] theorem at_fix (X : Frame N) (t : Time) : atTime t (fix X) = X := rfl

omit [NeZero N] in
theorem int_eq (P : Motion N) (e : Link N) : integral P e = J (P e) := rfl

omit [NeZero N] in
theorem average_eq (P : Motion N) (e : Link N) : average P e = mean (P e) := rfl

omit [NeZero N] in
theorem green_eq (P : Motion N) (e : Link N) : green P e = pin (P e) := rfl

omit [NeZero N] in
@[simp] theorem at_zero (P : Motion N) : atTime 0 (integral P) = 0 := by
  funext e
  rw [at_time,int_eq,J_zero]
  rfl

omit [NeZero N] in
@[simp] theorem at_one (P : Motion N) : atTime 1 (integral P) = average P := rfl

omit [NeZero N] in
@[simp] theorem average_fix (X : Frame N) : average (fix X) = X := by
  funext e
  rw [average_eq,fix_eq,mean_flat]

omit [NeZero N] in
@[simp] theorem average_green (P : Motion N) : average (green P) = 0 := by
  funext e
  rw [average_eq,green_eq,mean_pin]
  rfl

theorem fix_le (X : Frame N) : ‖fix X‖ ≤ ‖X‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => by
    rw [fix_eq,flat_norm]
    exact norm_le_pi_norm X e

theorem int_le (P : Motion N) : ‖integral P‖ ≤ ‖P‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e =>
    (J_le _).trans (norm_le_pi_norm P e)

theorem green_le (P : Motion N) : ‖green P‖ ≤ 2*‖P‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e =>
    (pin_le _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm P e) zero_le_two)

theorem at_le (P : Motion N) (t : Time) : ‖atTime t P‖ ≤ ‖P‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e =>
    ((P e).norm_coe_le_norm t).trans (norm_le_pi_norm P e)

def position (X : Frame N) (P : Motion N) := fix X + integral P

omit [NeZero N] in
@[simp] theorem start (X : Frame N) (P : Motion N) : atTime 0 (position X P) = X := by
  simp [position]

omit [NeZero N] in
theorem stop (X : Frame N) (P : Motion N) : atTime 1 (position X P) = X + average P := by
  simp [position]

theorem position_le (hx : ‖X‖ ≤ 1) (hp : ‖P‖ ≤ 1) : ‖position X P‖ ≤ 2 :=
  (norm_add_le _ _).trans (by linarith only [(fix_le _).trans hx,(int_le _).trans hp])

theorem position_sub (X : Frame N) (P R : Motion N) :
    ‖position X P - position X R‖ ≤ ‖P-R‖ := by
  rw [position,position,add_sub_add_left_eq_sub,← map_sub]
  exact int_le _

omit [NeZero N] in
theorem position_slope (X : Frame N) (P : Motion N) (e : Link N) :
    Slope (position X P e) (P e) := by
  simpa only [zero_add] using! (slope_flat (X e)).add (slope_J (P e))

end KS.Microscopic.Path
