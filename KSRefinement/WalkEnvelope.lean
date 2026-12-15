import KSRefinement.SpatialDistance
import KSRefinement.WalkExponential

/-!
# Spatial weights in a pair of opposite Poisson averages
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y a b : Vertex N} {u t r C : ℝ}

variable {f : Field N}

def walkCost : ℝ := 2 * exp 1

theorem walkCost_pos : 0 < walkCost := by unfold walkCost; positivity

/-- A weight for a walk at time t. We leave half the exponent available
for the extra Poisson factor when differentiating. -/
structure Diffusive (t r : ℝ) : Prop where
  time : 0 ≤ t
  pos : 0 < r
  small : 2*r ≤ 1
  scale : t*(2*r)^2 ≤ 1

/-- An exponential upper bound relative to a chosen vertex x. -/
def Envelope (f : Field N) (x : Vertex N) (C r : ℝ) :=
  ∀ y, |f y| ≤ C * exp (r * cells y x)

theorem move_pow (a : Vertex N) (n : ℕ) : move a ^ n = move (n • a) := by
  induction n with
  | zero => simp [move_zero]
  | succ n ih => rw [pow_succ,ih,succ_nsmul,move_add]

private def evaluate (f : Field N) (x : Vertex N) : Op N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj x).comp (ContinuousLinearMap.apply ℝ (Field N) f)

theorem Diffusive.forward_estimate (d : Diffusive t r) (a : Vertex N) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, |f (x+n • a)| ≤ C * exp (r * |(n:ℝ)-t|)) :
    |forward (move a) t f x| ≤ C * walkCost := by
  have hf := (forward_sum (move a) t).map (evaluate f x) (evaluate f x).continuous
  refine exponential_bound hf d.time ((abs_of_pos (by have := d.pos; positivity :
    0 < 2*r)).trans_le d.small) d.scale hC fun n => ?_
  rw [Function.comp_apply,move_pow,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (weight_nonneg d.time n)]
  change weight t n * |f (x + n • a)| ≤ _
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg d.time n)
  exact (h n).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [d.pos]) (abs_nonneg _))) hC)

theorem Diffusive.forward_derivative (d : Diffusive t r) (a : Vertex N) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, |f (x+n • a)| ≤ C * exp (r * |(n:ℝ)-t|)) :
    r * t * |(increment a * forward (move a) t) f x| ≤ C * walkCost := by
  have hf := ((forward_difference (move a) t).map (evaluate f x) (evaluate f x).continuous).mul_left r
  rw [← abs_of_nonneg (mul_nonneg d.pos.le d.time),← abs_mul,mul_assoc]
  have hr := d.pos
  refine exponential_bound hf d.time ((abs_of_pos (by positivity :
    0 < 2*r)).trans_le d.small) d.scale hC fun n => ?_
  rw [Function.comp_apply,move_pow,map_smul,smul_eq_mul,abs_mul,abs_of_pos hr,abs_mul,abs_mul,
    abs_of_nonneg (weight_nonneg d.time n)]
  change r * (|(n:ℝ)-t| * weight t n * |f (x+n • a)|) ≤ _
  have hw := weight_nonneg d.time n
  have he : r * |(n:ℝ)-t| ≤ exp (r * |(n:ℝ)-t|) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  calc
    _ = weight t n * (r * |(n:ℝ)-t| * |f (x+n • a)|) := by ring
    _ ≤ weight t n * (exp (r * |(n:ℝ)-t|) * (C * exp (r * |(n:ℝ)-t|))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he (h n) (abs_nonneg _) (exp_pos _).le) hw
    _ = _ := by rw [show 2*r*|(n:ℝ)-t| = r*|(n:ℝ)-t| + r*|(n:ℝ)-t| by ring,exp_add]; ring

theorem Envelope.reverse_walk (hf : Envelope f x C r) (d : Diffusive t r)
    (ha : step a) (hC : 0 ≤ C) (y : Vertex N) (m : ℕ) :
    |forward (move (-a)) t f (y+m • a)| ≤
      (C*walkCost*exp (r*cells y x)) * exp (r*|(m:ℝ)-t|) := by
  have hm := walkCost_pos
  rw [show C*walkCost*exp (r*cells y x) * exp (r*|(m:ℝ)-t|) =
      (C*exp (r*cells y x)*exp (r*|(m:ℝ)-t|))*walkCost by ring]
  apply d.forward_estimate _ (by positivity)
  intro n
  refine (hf _).trans ?_
  rw [mul_assoc C,mul_assoc C,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply exp_le_exp.mpr
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ d.pos.le
  refine (cells_triangle _ y x).trans ?_
  have hh := (ha.opposite y m n).trans (abs_sub_le (m:ℝ) t n)
  rw [abs_sub_comm t] at hh
  linarith only [hh]

theorem Envelope.line_bound (hf : Envelope f x C r) (d : Diffusive t r)
    (ha : step a) (hC : 0 ≤ C) :
    Envelope (NormedSpace.exp ℝ (t • line a) f) x (C*walkCost^2) r := by
  intro y
  have := walkCost_pos
  rw [line_exp,ContinuousLinearMap.mul_apply]
  apply (d.forward_estimate (C := C*walkCost*exp (r*cells y x)) a (by positivity) (hf.reverse_walk d ha hC y)).trans_eq
  ring

theorem Envelope.line_gradient (hf : Envelope f x C r) (d : Diffusive t r)
    (ha : step a) (hC : 0 ≤ C) :
    r*t*|(increment a * NormedSpace.exp ℝ (t • line a)) f x| ≤ C*walkCost^2 := by
  have := walkCost_pos
  rw [line_exp,← mul_assoc,ContinuousLinearMap.mul_apply]
  apply (d.forward_derivative (C := C*walkCost*exp (r*cells x x)) a (by positivity) (hf.reverse_walk d ha hC x)).trans_eq
  rw [cells_self,mul_zero,exp_zero]
  ring

end KS.SpatialHeat
