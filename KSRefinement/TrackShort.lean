import KSRefinement.TrackUnit

/-!
# Displacement estimates for the short path

We compare the velocity with zero and also with the solution at
zero magnetic coupling. The latter comparison is quadratic in time.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

theorem force_le (hq : ‖Q‖ ≤ 2) : ‖force Q‖ ≤ 64 :=
  (Pair.force_bound (Q := Q) (H := Q) (d := 0) ⟨hq,hq,by simp⟩).left

theorem step_change (hx : ‖X‖ ≤ 3/2) (hp : ‖P‖ ≤ 1/32) (Y : Frame N) (s : ℝ) :
    ‖step X Y s P - step X Y 0 P‖ ≤ 128 * s^2 := by
  have he : step X Y s P - step X Y 0 P =
      -(s^2 • green (force (position X P))) := by
    simp only [step,rhs,acceleration,map_sub,map_smul,zero_pow (by decide : 2 ≠ 0),
      add_sub_add_left_eq_sub]
    ext e t : 2
    simp [sub_eq_add_neg]
  rw [he,norm_neg]
  refine (norm_smul (s^2) (green (force (position X P)))).trans_le ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_comm (128:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (green_le _).trans (by linarith only [force_le (position_bound hx hp)])

theorem Solves.stability (h : Solves X Y s P) (hw : Window X Y s) (hr : ‖R‖ ≤ 1/32) :
    ‖P-R‖ ≤ 2*‖step X Y s R - R‖ := by
  have hs := step_sub hw.base.le Y hw.time.le h.small hr
  rw [h.equation] at hs
  linarith only [hs,norm_sub_le_norm_sub_add_norm_sub P (step X Y s R) R]

theorem Solves.free (h : Solves X Y s P) (hw : Window X Y s) (h₀ : Solves X Y 0 R) :
    ‖P-R‖ ≤ 256*s^2 := by
  refine (h.stability hw h₀.small).trans ?_
  have he := step_change hw.base.le h₀.small Y s
  rw [h₀.equation] at he
  linarith only [he]

theorem Solves.speed_le (h : Solves X Y s P) (hw : Window X Y s) :
    ‖P‖ ≤ 2*‖Y-X‖ + 256*s^2 := by
  have hi := h.stability hw (R := 0) (by simp)
  rw [sub_zero,sub_zero] at hi
  have he := step_change hw.base.le (P := 0) (by simp) Y s
  have h₀ : step X Y 0 0 = fix (Y-X) := by
    simp [step,rhs,acceleration]
    ext e t : 2
    simp
  rw [h₀] at he
  linarith only [hi,he,fix_le (Y-X),norm_sub_norm_le (step X Y s 0) (fix (Y-X))]

theorem Solves.short (h : Solves X Y s P) (hx : ‖X‖ < 3/2)
    (hy : ‖Y-X‖ < 1/1024) (hs : |s| < 1/256) : ‖P‖ < 1/128 := by
  have hw : Window X Y s :=
    ⟨hx,hy.trans (by norm_num),hs.trans (by norm_num)⟩
  have he : s^2 < (1/256:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hs (abs_nonneg _) (by decide)
  linarith only [h.speed_le hw,hy,he]

theorem position_displacement (X : Frame N) (P : Motion N) (t : Time) :
    ‖atTime t (position X P) - X‖ ≤ t.val * ‖P‖ := by
  rw [position,map_add,at_fix,add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg t.property.1 (norm_nonneg _))).mpr fun e => ?_
  exact (primitive_le (P e) t).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm P e) t.property.1)

theorem Window.restrict (h : Window X Y s) (hp : ‖P‖ < 1/128) (t : Time) :
    Window X (atTime t (position X P)) (t.val * s) := by
  refine ⟨h.base,(position_displacement X P t).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hp),?_⟩
  rw [abs_mul,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt h.time

end KS.Microscopic.Path
