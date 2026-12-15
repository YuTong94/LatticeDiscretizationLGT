import KSRefinement.TrackRestrict

/-!
# Compatibility of the boundary problem with shorter times
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

theorem accel_scale (s u : ℝ) (x v z : Quat) :
    accel (u*s) x (u • v) z = u^2 • accel s x v z := by
  simp only [accel,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,smul_sub,smul_smul,mul_neg]

omit [NeZero N] in
theorem staple_part (Q : Motion N) (u t : Time) (e : Link N) :
    staple (part u Q) e t = staple Q e (u*t) := by
  simp only [staple,Pi.add_apply,Pi.mul_apply,Pi.star_apply,Function.comp_apply,
    ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply,part_at]

theorem compress_mul (g : Track Quat) (u t : Time) :
    (u.val^2 • compress u g) t = u.val^2 • g (u*t) := rfl

omit [NeZero N] in
theorem rhs_scale (X : Frame N) (s : ℝ) (P : Motion N) (u : Time) (e : Link N) :
    rhs X (u.val*s) (scaled u P) e = u.val^2 • compress u (rhs X s P e) := by
  apply ContinuousMap.ext
  intro t
  rw [compress_mul]
  simp only [rhs,scaled_position,acceleration_at,scaled_at,part_at,accel_scale,staple_part]

theorem Solves.restrict (h : Solves X Y s P) (u : Time) :
    Solves X (atTime u (position X P)) (u.val*s) (scaled u P) := by
  refine ⟨(scaled_le P u).trans h.small,?_⟩
  have he (e : Link N) : Slope (scaled u P e) (rhs X (u.val*s) (scaled u P) e) := by
    rw [rhs_scale,sq,← smul_smul]
    exact ((h.slope e).restrict u).smul _
  rw [step,← scaled_average]
  funext e
  exact (he e).recover.symm

theorem Window.speed_part (h : Window X Y s) (hv : ‖speed X Y s‖ < 1/128) (u : Time) :
    speed X (atTime u (path X Y s)) (u.val*s) = scaled u (speed X Y s) :=
  by
    have ht := h.restrict (P := speed X Y s) hv u
    unfold path
    exact Solves.unique (P := speed X (atTime u (position X (speed X Y s))) (u.val*s))
      (R := scaled u (speed X Y s)) ht.solves (h.solves.restrict u) ht

end KS.Microscopic.Path
