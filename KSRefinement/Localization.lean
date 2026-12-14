import KSRefinement.DecayBasic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Transfer of a flat gap by localization, §4.3

A quadratic partition of unity lets each localization use its own flat
reference matrix, e.g. in a different gauge frame. Only the matrix entries
on the support of that window are compared. Exponential row bounds give
the second moment needed for the localization error. None of the estimates
counts the windows or the sites.
-/

noncomputable section
open Finset Real
namespace KS.Decay

variable {X I : Type} [Fintype X] [Fintype I]

private lemma ims_scalar (a x y : ℝ) :
    2 * (x * a * y) ≤ |a| * x ^ 2 + |a| * y ^ 2 := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg h (sq_nonneg (x - y))]
  · rw [abs_of_nonpos h]
    linarith only [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x + y))]

private lemma ims_upper (A : Matrix X X ℝ) {r : ℝ}
    (hsym : ∀ i j, A i j = A j i) (hrow : ∀ i, ∑ j, |A i j| ≤ r) (v : X → ℝ) :
    quad A v ≤ r * mass v := by
  have h : ∑ i, ∑ j, |A i j| * v i ^ 2 ≤ r * mass v := by
    rw [mass, mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have hh : ∑ i, ∑ j, |A i j| * v j ^ 2 ≤ r * mass v := by
    rw [sum_comm]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)) h
    rw [hsym j i]
  have h₂ : 2 * quad A v ≤ (r * mass v) + (r * mass v) := by
    apply le_trans _ (add_le_add h hh)
    rw [quad, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => ims_scalar _ _ _
  linarith

/-- The mass is exactly preserved when summed over the windows. -/
theorem ims_mass (φ : I → X → ℝ) (partition : ∀ i, ∑ a, (φ a i)^2 = 1) (v : X → ℝ) :
    ∑ a, mass (φ a * v) = mass v := by
  simp only [mass, Pi.mul_apply, mul_pow]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, partition, one_mul]

/-- The kernel of the error is the Hessian times a squared difference. -/
def imsError (φ : I → X → ℝ) (H : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => -((∑ a, (φ a i - φ a j)^2) / 2) * H i j

theorem ims_identity (H : Matrix X X ℝ) (φ : I → X → ℝ)
    (partition : ∀ i, ∑ a, (φ a i)^2 = 1) (v : X → ℝ) :
    ∑ a, quad H (φ a * v) = quad H v + quad (imsError φ H) v := by
  unfold quad
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : ∑ a, (φ a i - φ a j)^2 = 2 - 2 * ∑ a, φ a i * φ a j := by
    simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, partition]
    ring
  simp only [imsError, Matrix.of_apply, Pi.mul_apply, h]
  calc
    _ = ∑ a, (φ a i * φ a j) * (v i * H i j * v j) := by
      exact sum_congr rfl fun a _ => by ring
    _ = _ := by rw [← sum_mul]; ring

/-- A row comparison in one box is sufficient for its localized gap. -/
theorem window_gap {g ε : ℝ} {H F : Matrix X X ℝ}
    (hsym : ∀ i j, H i j = H j i) (hf : Gap g F) (hsf : ∀ i j, F i j = F j i)
    (φ : X → ℝ) (hnear : ∀ i, ∑ j, (if φ i ≠ 0 ∧ φ j ≠ 0 then |H i j - F i j| else 0) ≤ ε)
    (v : X → ℝ) :
    (g - ε) * mass (φ * v) ≤ quad H (φ * v) := by
  let D : Matrix X X ℝ := Matrix.of fun i j => if φ i ≠ 0 ∧ φ j ≠ 0 then F i j - H i j else 0
  have hd (i j) : D i j = D j i := by
    simp only [D, Matrix.of_apply]
    simp only [hsym i j, hsf i j, and_comm]
  have hr (i) : ∑ j, |D i j| ≤ ε := by
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (hnear i)
    simp only [D, Matrix.of_apply, apply_ite abs, abs_zero, abs_sub_comm (F i j) (H i j)]
  have he : quad D (φ * v) = quad F (φ * v) - quad H (φ * v) := by
    unfold quad
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hi : φ i = 0
    · simp [hi]
    by_cases hj : φ j = 0
    · simp [hj]
    simp only [D, Matrix.of_apply, if_pos (And.intro hi hj), mul_sub, sub_mul]
  have hu := ims_upper D hd hr (φ * v)
  rw [he] at hu
  linarith only [hu, hf (φ * v)]

variable [PseudoMetricSpace X]

private theorem ims_factor {L μ M t r : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (hM : 0 < M)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (h : t ≤ L * r^2 / M^2) :
    |-(t/2)| ≤ L / (M^2 * μ^2) * exp (μ*r) := by
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ t/2)]
  have hp : μ^2 * r^2 / 2 ≤ exp (μ*r) := by
    have he := Real.pow_div_factorial_le_exp (μ*r) (mul_nonneg hμ.le hr) 2
    simpa only [mul_pow, show (2:ℕ).factorial = 2 by decide, Nat.cast_ofNat] using he
  calc
    _ ≤ L * r^2 / M^2 / 2 := by linarith
    _ = L / (M^2 * μ^2) * (μ^2 * r^2 / 2) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem ims_bound {μ C L M : ℝ} {H : Matrix X X ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (hM : 0 < M) (hsym : ∀ i j, H i j = H j i) (hrows : Rows μ C H)
    (φ : I → X → ℝ)
    (smooth : ∀ i j, ∑ a, (φ a i - φ a j)^2 ≤ L * dist i j ^ 2 / M ^ 2) (v : X → ℝ) :
    quad (imsError φ H) v ≤ L*C/(M^2*μ^2) * mass v := by
  apply ims_upper
  · intro i j
    simp only [imsError, Matrix.of_apply]
    rw [hsym i j]
    congr 3
    exact sum_congr rfl fun a _ => by ring
  · intro i
    rw [show L*C/(M^2*μ^2) = L/(M^2*μ^2)*C by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrows i) (by positivity : 0 ≤ L/(M^2*μ^2)))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [imsError, Matrix.of_apply, abs_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ims_factor hμ hL hM
      (sum_nonneg fun _ _ => sq_nonneg _) dist_nonneg (smooth i j)) (abs_nonneg _)

/-- Transfer the flat gap to the entire Hessian at a cost independent of the
volume, the number of windows and the choice of local gauge frames. -/
theorem localized_gap {H : Matrix X X ℝ} {μ C g M L ε : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hM : 0 < M)
    (hsym : ∀ i j, H i j = H j i) (hrows : Rows μ C H)
    (φ : I → X → ℝ) (partition : ∀ i, ∑ a, (φ a i)^2 = 1)
    (smooth : ∀ i j, ∑ a, (φ a i - φ a j)^2 ≤ L * dist i j ^ 2 / M ^ 2)
    (flat : I → Matrix X X ℝ) (hflat : ∀ a, Gap g (flat a))
    (hflat_sym : ∀ a i j, flat a i j = flat a j i)
    (hnear : ∀ a i, ∑ j, (if φ a i ≠ 0 ∧ φ a j ≠ 0 then |H i j - flat a i j| else 0) ≤ ε) :
    Gap (g - ε - L*C/(M^2*μ^2)) H := by
  intro v
  have lower := sum_le_sum (s := univ) fun a _ =>
    window_gap hsym (hflat a) (hflat_sym a) (φ a) (hnear a) v
  rw [← mul_sum, ims_mass φ partition v, ims_identity H φ partition v] at lower
  linarith only [lower, ims_bound hμ hL hM hsym hrows φ smooth v]

theorem localized_half_gap {H : Matrix X X ℝ} {μ C g M L ε : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hM : 0 < M)
    (hsym : ∀ i j, H i j = H j i) (hrows : Rows μ C H)
    (φ : I → X → ℝ) (partition : ∀ i, ∑ a, (φ a i)^2 = 1)
    (smooth : ∀ i j, ∑ a, (φ a i - φ a j)^2 ≤ L * dist i j ^ 2 / M ^ 2)
    (flat : I → Matrix X X ℝ) (hflat : ∀ a, Gap g (flat a))
    (hflat_sym : ∀ a i j, flat a i j = flat a j i)
    (hnear : ∀ a i, ∑ j, (if φ a i ≠ 0 ∧ φ a j ≠ 0 then |H i j - flat a i j| else 0) ≤ ε)
    (hε : ε ≤ g / 4) (hscale : L*C / (M^2*μ^2) ≤ g / 4) :
    Gap (g / 2) H := by
  intro v
  apply le_trans _ (localized_gap hμ hL hM hsym hrows φ partition smooth flat hflat hflat_sym hnear v)
  exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun i _ => sq_nonneg _)

end KS.Decay
