import KSRefinement.AliasWeight
import KSRefinement.DiskBounds

/-!
# Continued phases of the fine grid

There are two signs. Reversing the frequency replaces conjugation in
the real symbol, keeping the dependence on complex momentum holomorphic.
-/

noncomputable section
namespace KS.Strip
open Fiber Real Finset Metric Tent
open scoped ComplexConjugate

abbrev Point := Dir → ℂ

def center (θ : Momentum) : Point := fun i => θ i
def direction (rev : Bool) : ℂ := if rev then -Complex.I else Complex.I

variable {N : ℕ} {θ : Momentum} {z : Point}

def momentum (z : Point) (m : Alias N) (i : Dir) := z i + 2 * (π:ℂ) * (m i).val

def wave (rev : Bool) (z : Point) (m : Alias N) (i : Dir) :=
  Complex.exp (momentum z m i / N * direction rev)

def diff (rev : Bool) (z : Point) (m : Alias N) (i : Dir) :=
  (N:ℂ) * (wave rev z m i - 1)

theorem wave_holo (rev : Bool) (m : Alias N) (i : Dir) :
    Differentiable ℂ (fun z => wave rev z m i) := by
  unfold wave momentum
  fun_prop

theorem diff_holo (rev : Bool) (m : Alias N) (i : Dir) :
    Differentiable ℂ (fun z => diff rev z m i) := by
  exact (differentiable_const _).mul ((wave_holo rev m i).sub (differentiable_const _))

@[simp] theorem direction_norm (rev : Bool) : ‖direction rev‖ = 1 := by
  cases rev <;> simp [direction]

theorem momentum_real (θ : Momentum) (m : Alias N) (i : Dir) :
    momentum (center θ) m i = (shifted θ m i:ℂ) := by
  simp [momentum,center,shifted]

@[simp] theorem wave_real (θ : Momentum) (m : Alias N) (i : Dir) :
    wave false (center θ) m i = phase (shifted θ m i / N) := by
  simp [wave,momentum_real,direction,phase]

@[simp] theorem reverse_real (θ : Momentum) (m : Alias N) (i : Dir) :
    wave true (center θ) m i = conj (phase (shifted θ m i / N)) := by
  rw [← phase_neg]
  simp [wave,momentum_real,direction,phase]

@[simp] theorem diff_real (θ : Momentum) (m : Alias N) (i : Dir) :
    diff false (center θ) m i = q θ m i := by rw [diff,wave_real]; rfl

@[simp] theorem diff_reverse (θ : Momentum) (m : Alias N) (i : Dir) :
    diff true (center θ) m i = conj (q θ m i) := by simp [diff,q]

theorem real_unit (θ : Momentum) (rev : Bool) (m : Alias N) (i : Dir) :
    ‖wave rev (center θ) m i‖ = 1 := by cases rev <;> simp [phase_norm]

theorem real_diff (θ : Momentum) (rev : Bool) (m : Alias N) (i : Dir) :
    ‖diff rev (center θ) m i‖ = ‖q θ m i‖ := by cases rev <;> simp

theorem coordinate (h : z ∈ ball (center θ) 1) (i : Dir) : ‖z i - center θ i‖ ≤ 1 :=
  (norm_le_pi_norm (z-center θ) i).trans (by rw [mem_ball,dist_eq_norm] at h; exact h.le)

def shift (rev : Bool) (N : ℕ) (θ : Momentum) (z : Point) (i : Dir) :=
  (z i - center θ i) / N * direction rev

theorem translation (rev : Bool) (θ : Momentum) (z : Point) (m : Alias N) (i : Dir) :
    wave rev z m i = wave rev (center θ) m i * Complex.exp (shift rev N θ z i) := by
  rw [wave,wave,← Complex.exp_add]
  congr 1
  unfold momentum shift
  ring

theorem shift_bound (h : z ∈ ball (center θ) 1) (rev : Bool) (N : ℕ) (i : Dir) :
    ‖shift rev N θ z i‖ ≤ 1/(N:ℝ) := by
  rw [shift,norm_mul,norm_div,direction_norm,mul_one,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (coordinate h i) (Nat.cast_nonneg _)

theorem shift_small (hN : 0 < N) (h : z ∈ ball (center θ) 1) (rev : Bool) (i : Dir) :
    ‖shift rev N θ z i‖ ≤ 1 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  exact (shift_bound h _ _ _).trans (one_div_le_one_div_of_le zero_lt_one hn |>.trans_eq
    (one_div_one))

theorem diff_change (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (rev : Bool) (m : Alias N) (i : Dir) :
    ‖diff rev z m i - diff rev (center θ) m i‖ ≤ 2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [diff,diff,← mul_sub,sub_sub_sub_cancel_right,translation rev θ z,
    ← mul_sub_one,norm_mul,norm_mul,real_unit,one_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le (shift_small hN h rev i))
    hn.le).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (shift_bound h rev _ i) zero_le_two) hn.le).trans_eq (by field_simp)

theorem diff_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (rev : Bool) (m : Alias N) (i : Dir) :
    ‖diff rev z m i‖ ≤ 2 * bump θ m := by
  have hh := (norm_sub_norm_le _ _).trans (diff_change hN h rev m i)
  rw [real_diff] at hh
  unfold bump
  linarith only [hh,axis_le θ m i,sqrt_nonneg (lambda θ m)]

theorem wave_pow (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (rev : Bool) (m : Alias N) (i : Dir) {j : ℕ} (hj : j ≤ N) :
    ‖wave rev z m i ^ j‖ ≤ 3 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : ‖(j:ℂ) * shift rev N θ z i‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul (by exact_mod_cast hj : (j:ℝ) ≤ N) (shift_bound h _ _ _)
      (norm_nonneg _) hn.le).trans_eq (mul_div_cancel₀ _ hn.ne')
  rw [translation rev θ z,mul_pow,← Complex.exp_natCast_mul,norm_mul,norm_pow,real_unit,one_pow,one_mul]
  have hu := (norm_sub_norm_le _ _).trans (Complex.norm_exp_sub_one_le he)
  rw [norm_one] at hu
  linarith only [hu,he]

end KS.Strip
