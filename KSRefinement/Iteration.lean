import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite iteration in Section 4

The index `n` counts grouped steps of ratio `s`, starting at a common mesh `a`.
At mesh `R = a s^n`, the desired comparison factor is `(s ^ (-p)) ^ n`.
The constants in `UniformRate` are uniform in an arbitrary extra index, such
as the choice of the two microscopic cutoffs. We work with additive maps
on normed additive commutative groups. Only products of the diagonal maps
need decay estimates, so a prefactor in such an estimate occurs just once.

The hypotheses about the rooted kernels, the lower-order forcing terms and
the Gaussian input are explicit in `triangularRate` and `triangularComparison`.
These are the analytic inputs to the iteration.
-/

noncomputable section
open Finset
namespace KS.Iteration

/-! ## Scalar estimates -/

/-- The forcing at step j first enters the trajectory at step j+1. -/
def convolution (q ρ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, q ^ (n - (j + 1)) * ρ ^ j

theorem convolution_succ (q ρ : ℝ) (n : ℕ) :
    convolution q ρ (n + 1) = q * convolution q ρ n + ρ ^ n := by
  unfold convolution
  rw [sum_range_succ, mul_sum, Nat.sub_self, pow_zero, one_mul]
  refine congrArg (· + ρ ^ n) (sum_congr rfl ?_)
  intro j hj
  have hj' : j < n := mem_range.mp hj
  rw [show n + 1 - (j + 1) = n - (j + 1) + 1 by omega, pow_succ]
  ring

/-- The exact comparison sum, in a form also valid for q = ρ. -/
theorem convolution_identity (q ρ : ℝ) (n : ℕ) :
    (ρ - q) * convolution q ρ n = ρ ^ n - q ^ n := by
  induction n with
  | zero => simp [convolution]
  | succ n ih =>
    rw [convolution_succ, pow_succ, pow_succ]
    calc
      _ = q * ((ρ - q) * convolution q ρ n) + (ρ - q) * ρ ^ n := by ring
      _ = _ := by rw [ih]; ring

theorem convolution_le {q ρ : ℝ} (hq : 0 ≤ q) (h : q < ρ) (n : ℕ) :
    convolution q ρ n ≤ ρ ^ n / (ρ - q) := by
  apply (le_div_iff₀ (sub_pos.mpr h)).2
  rw [mul_comm, convolution_identity]
  exact sub_le_self _ (pow_nonneg hq n)

/-- If a step costs at most C r², the total through the step ending at
a s^n has the same quadratic order, independently of the number of steps. -/
theorem sum_shell_cost {s a C : ℝ} (hs : 1 < s) (hC : 0 ≤ C)
    {cost : ℕ → ℝ} (hcost : ∀ j, cost j ≤ C * (a * s ^ j) ^ 2) (n : ℕ) :
    ∑ j ∈ range n, cost j ≤ C * (a * s ^ n) ^ 2 / (s ^ 2 - 1) := by
  have hd : 0 < s ^ 2 - 1 := by nlinarith
  apply (le_div_iff₀ hd).2
  induction n with
  | zero => simpa using mul_nonneg hC (sq_nonneg a)
  | succ n ih =>
    rw [sum_range_succ, add_mul]
    calc
      _ ≤ C * (a * s ^ n) ^ 2 + C * (a * s ^ n) ^ 2 * (s ^ 2 - 1) :=
        add_le_add ih (mul_le_mul_of_nonneg_right (hcost n) hd.le)
      _ = _ := by rw [pow_succ s n]; ring

/-! ## Ordered products and the variation of constants formula -/

section Evolution
variable {E : Type*} [NormedAddCommGroup E]

/-- The ordered product between steps m and n, with identity for n ≤ m. -/
def evolution (D : ℕ → E →+ E) (m : ℕ) : ℕ → E →+ E
  | 0 => AddMonoidHom.id E
  | n + 1 => if m ≤ n then (D n).comp (evolution D m n) else AddMonoidHom.id E

@[simp] theorem evolution_self (D : ℕ → E →+ E) (m : ℕ) (v : E) :
    evolution D m m v = v := by
  cases m <;> simp [evolution]

theorem evolution_succ (D : ℕ → E →+ E) {m n : ℕ} (h : m ≤ n) (v : E) :
    evolution D m (n + 1) v = D n (evolution D m n v) := by
  simp [evolution, h]

/-- The exact solution of (15), allowing a different diagonal map at each step. -/
theorem variation_of_constants {D : ℕ → E →+ E} {x F : ℕ → E}
    (step : ∀ n, x (n + 1) = D n (x n) + F n) (n : ℕ) :
    x n = evolution D 0 n (x 0) +
      ∑ j ∈ range n, evolution D (j + 1) n (F j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step n, ih, map_add, map_sum, sum_range_succ, evolution_self,
      evolution_succ D (Nat.zero_le n), add_assoc]
    have hsum : (∑ j ∈ range n, D n (evolution D (j + 1) n (F j))) =
        ∑ j ∈ range n, evolution D (j + 1) (n + 1) (F j) := by
      refine sum_congr rfl ?_
      intro j hj
      exact (evolution_succ D (Nat.succ_le_of_lt (mem_range.mp hj)) (F j)).symm
    rw [hsum]

/-- A single product bound with prefactor C yields a depth-independent
bound even when the norm of a single diagonal map can exceed one. -/
theorem rate_of_product_bound {D : ℕ → E →+ E} {x F : ℕ → E}
    {A B C q ρ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hgap : q < ρ)
    (prod : ∀ m n, m ≤ n → ∀ v, ‖evolution D m n v‖ ≤ C * q ^ (n - m) * ‖v‖)
    (zero : ‖x 0‖ ≤ A)
    (step : ∀ n, x (n + 1) = D n (x n) + F n)
    (force : ∀ n, ‖F n‖ ≤ B * ρ ^ n) (n : ℕ) :
    ‖x n‖ ≤ C * (A + B / (ρ - q)) * ρ ^ n := by
  have hinit : ‖evolution D 0 n (x 0)‖ ≤ C * ρ ^ n * A := by
    refine (prod 0 n (Nat.zero_le n) (x 0)).trans ?_
    rw [Nat.sub_zero]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hgap.le n) hC)
      zero (norm_nonneg _) (mul_nonneg hC (pow_nonneg (hq.trans hgap.le) n))
  have hsum : ‖∑ j ∈ range n, evolution D (j + 1) n (F j)‖ ≤
      C * B * convolution q ρ n := by
    unfold convolution
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j hj
    have hj' : j + 1 ≤ n := mem_range.mp hj
    calc
      _ ≤ C * q ^ (n - (j + 1)) * ‖F j‖ := prod _ _ hj' _
      _ ≤ C * q ^ (n - (j + 1)) * (B * ρ ^ j) :=
        mul_le_mul_of_nonneg_left (force j) (mul_nonneg hC (pow_nonneg hq _))
      _ = _ := by ring
  rw [variation_of_constants step n]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ C * ρ ^ n * A + C * B * convolution q ρ n := add_le_add hinit hsum
    _ ≤ C * ρ ^ n * A + C * B * (ρ ^ n / (ρ - q)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (convolution_le hq hgap n)
        (mul_nonneg hC hB))
    _ = _ := by ring

end Evolution

/-! ## The finite degree set in (2)

The main argument takes J = 5. The same indexing covers the higher fixed order
in the alternative conditional response argument.
-/

structure Degree (J : ℕ) where
  ell : ℕ
  k : ℕ
  minDeg : 2 ≤ k
  budget : 2 * ell + k ≤ 2 * J + 2

namespace Degree
variable {J : ℕ}

/-- Lexicographic order, with loop order first. -/
def Earlier (d e : Degree J) : Prop :=
  d.ell < e.ell ∨ (d.ell = e.ell ∧ d.k < e.k)

def rank (d : Degree J) : ℕ := (2 * J + 3) * d.ell + d.k

theorem rank_lt {d e : Degree J} (h : Earlier d e) : d.rank < e.rank := by
  unfold rank
  rcases h with h | ⟨h, hk⟩
  · have hmul := Nat.mul_le_mul_left (2 * J + 3) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hmul
    have := d.budget
    omega
  · rw [h]
    exact Nat.add_lt_add_left hk _

theorem loop_le (d : Degree J) : d.ell ≤ J := by
  have := d.budget
  have := d.minDeg
  omega

/-- Both indices are bounded uniformly at fixed order J. -/
instance : Finite (Degree J) := by
  let encode : Degree J → Fin (J + 1) × Fin (2 * J + 3) := fun d =>
    (⟨d.ell, Nat.lt_succ_of_le d.loop_le⟩, ⟨d.k, by have := d.budget; omega⟩)
  apply Finite.of_injective encode
  intro d e h
  have he : d.ell = e.ell := congrArg (fun z => z.1.val) h
  have hk : d.k = e.k := congrArg (fun z => z.2.val) h
  cases d
  cases e
  simp_all only [mk.injEq]

theorem rank_bound (d : Degree J) : d.rank ≤ (2 * J + 3) * J + (2 * J + 2) := by
  have := d.budget
  exact Nat.add_le_add (Nat.mul_le_mul_left _ d.loop_le) (by omega)

/-- The bound on input derivatives in Section 4.5 is closed under the cutoff. -/
theorem input_budget (d : Degree J) {j r : ℕ}
    (hj : j ≤ d.ell) (hr : r ≤ d.k + 2 * (d.ell - j)) :
    2 * j + r ≤ 2 * J + 2 := by
  have := d.budget
  omega

/-- The smallest power before the logarithmic loss in (4) is 5.37. -/
theorem first_omitted_power (ell : ℕ) :
    (537 : ℝ) / 100 ≤ (ell : ℝ) - 1 + 49 / 100 * (13 - 2 * (ell : ℝ)) := by
  linarith [Nat.cast_nonneg (α := ℝ) ell]

def Gaussian (d : Degree J) : Prop := d.ell = 0 ∧ d.k = 2

def exponent (d : Degree J) : ℝ := 4 - (d.ell : ℝ) - 2 * (d.k : ℝ)

/-- Child count, action rescaling and one curl bound per input give (17). -/
theorem scaling_identity (d : Degree J) {n : ℝ} (hn : 0 < n) :
    n ^ 3 * n ^ ((1 : ℝ) - d.ell) * (n ^ (-2 : ℝ)) ^ d.k = n ^ d.exponent := by
  rw [← Real.rpow_natCast n 3, ← Real.rpow_mul_natCast hn.le,
    ← Real.rpow_add hn, ← Real.rpow_add hn]
  congr 1
  unfold exponent
  push_cast
  ring

theorem exponent_gaussian {d : Degree J} (h : d.Gaussian) : d.exponent = 0 := by
  simp [exponent, h.1, h.2]
  norm_num

theorem exponent_le {d : Degree J} (h : ¬ d.Gaussian) : d.exponent ≤ -1 := by
  have hm := d.minDeg
  unfold Gaussian at h
  have hnat : 5 ≤ d.ell + 2 * d.k := by omega
  have hr : (5 : ℝ) ≤ d.ell + 2 * (d.k : ℝ) := by exact_mod_cast hnat
  unfold exponent
  linarith

theorem exponent_eq_neg_one (d : Degree J) :
    d.exponent = -1 ↔ d.ell = 1 ∧ d.k = 2 := by
  unfold exponent
  constructor
  · intro h
    have hr : (d.ell : ℝ) + 2 * (d.k : ℝ) = 5 := by linarith
    have hnat : d.ell + 2 * d.k = 5 := by exact_mod_cast hr
    have := d.minDeg
    omega
  · rintro ⟨he, hk⟩
    rw [he, hk]
    norm_num

theorem rate_gap {d : Degree J} (h : ¬ d.Gaussian)
    {s p : ℝ} (hs : 1 < s) (hp : p < 1) :
    s ^ d.exponent < s ^ (-p) :=
  Real.rpow_lt_rpow_of_exponent_lt hs (by linarith [exponent_le h])

end Degree

theorem grouped_power {s : ℝ} (hs : 0 ≤ s) (p : ℝ) (n : ℕ) :
    (s ^ p) ^ n = (s ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hs, mul_comm, Real.rpow_natCast_mul hs]

theorem rate_as_mesh_ratio {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (p : ℝ) (n : ℕ) :
    (s ^ (-p)) ^ n = (a / (a * s ^ n)) ^ p := by
  rw [grouped_power hs, div_mul_eq_div_div, div_self ha.ne', one_div,
    Real.inv_rpow (pow_nonneg hs n), Real.rpow_neg (pow_nonneg hs n)]

/-! ## Uniformity in the cutoffs -/

section Uniform
variable {ι E : Type*} [NormedAddCommGroup E]

/-- The extra index i can vary with both microscopic cutoffs. -/
def UniformRate (ρ : ℝ) (x : ι → ℕ → E) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i n, ‖x i n‖ ≤ A * ρ ^ n

theorem UniformRate.add {ρ : ℝ} {x y : ι → ℕ → E}
    (hx : UniformRate ρ x) (hy : UniformRate ρ y) :
    UniformRate ρ (fun i n => x i n + y i n) := by
  obtain ⟨A, hA, ha⟩ := hx
  obtain ⟨B, hB, hb⟩ := hy
  refine ⟨A + B, add_nonneg hA hB, fun i n => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha i n) (hb i n))

theorem UniformRate.weaken {s p p' : ℝ} (hs : 1 < s) (hp : p' ≤ p) {x : ι → ℕ → E}
    (h : UniformRate (s ^ (-p)) x) : UniformRate (s ^ (-p')) x := by
  obtain ⟨A, hA, ha⟩ := h
  refine ⟨A, hA, fun i n => (ha i n).trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  exact pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hs.le) _)
    (Real.rpow_le_rpow_of_exponent_le hs.le (neg_le_neg hp)) _

/-- Uniform (17) is an explicit hypothesis about the actual operator products. -/
def ProductEstimate {J : ℕ} (s : ℝ) (d : Degree J) (D : ι → ℕ → E →+ E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i m n, m ≤ n → ∀ v,
    ‖evolution (D i) m n v‖ ≤ C * (s ^ (n - m)) ^ d.exponent * ‖v‖

theorem uniform_step {J : ℕ} {s p : ℝ} {d : Degree J}
    (hs : 1 < s) (hp : p < 1) (hd : ¬ d.Gaussian)
    {D : ι → ℕ → E →+ E} {x F : ι → ℕ → E}
    (prod : ProductEstimate s d D)
    (zero : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖x i 0‖ ≤ A)
    (step : ∀ i n, x i (n + 1) = D i n (x i n) + F i n)
    (force : UniformRate (s ^ (-p)) F) :
    UniformRate (s ^ (-p)) x := by
  obtain ⟨C, hC, hc⟩ := prod
  obtain ⟨A, hA, ha⟩ := zero
  obtain ⟨B, hB, hb⟩ := force
  have hs₀ : 0 ≤ s := zero_le_one.trans hs.le
  have hgap := Degree.rate_gap hd hs hp
  refine ⟨C * (A + B / (s ^ (-p) - s ^ d.exponent)),
    mul_nonneg hC (add_nonneg hA (div_nonneg hB (sub_nonneg.mpr hgap.le))), ?_⟩
  intro i n
  apply rate_of_product_bound hB hC (Real.rpow_nonneg hs₀ d.exponent) hgap
    _ (ha i) (step i) (hb i) n
  intro m l hml v
  rw [grouped_power hs₀]
  exact hc i m l hml v

end Uniform

/-! ## Closing the finite system

Each degree may have its own normed space. The lower-order estimate on F
is local to one step. The conclusion propagates it to arbitrary depth.
-/

section Triangular
variable {ι : Type*} {J : ℕ}
variable {E : Degree J → Type*} [∀ d, NormedAddCommGroup (E d)]
variable {s p : ℝ}
variable {D D' : ∀ d, ι → ℕ → E d →+ E d}
variable {x y F F' : ∀ d, ι → ℕ → E d}

theorem triangularRate (hs : 1 < s) (hp : p < 1)
    (gauss : ∀ d, d.Gaussian → UniformRate (s ^ (-p)) (x d))
    (prod : ∀ d, ¬ d.Gaussian → ProductEstimate s d (D d))
    (zero : ∀ d, ¬ d.Gaussian → ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖x d i 0‖ ≤ A)
    (step : ∀ d, ¬ d.Gaussian → ∀ i n,
      x d i (n + 1) = D d i n (x d i n) + F d i n)
    (forcing : ∀ d, ¬ d.Gaussian →
      (∀ e, e.Earlier d → UniformRate (s ^ (-p)) (x e)) →
      UniformRate (s ^ (-p)) (F d)) :
    ∀ d, UniformRate (s ^ (-p)) (x d) := by
  suffices h : ∀ n : ℕ, ∀ d : Degree J, d.rank = n → UniformRate (s ^ (-p)) (x d)
    from fun d => h d.rank d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d heq
    by_cases hd : d.Gaussian
    · exact gauss d hd
    refine uniform_step hs hp hd (prod d hd) (zero d hd) (step d hd) (forcing d hd ?_)
    intro e he
    exact ih e.rank ((Degree.rank_lt he).trans_eq heq) e rfl

/-- Taking p = 0 proves the one-family boundedness statement first. -/
theorem triangularBound (hs : 1 < s)
    (gauss : ∀ d, d.Gaussian → UniformRate 1 (x d))
    (prod : ∀ d, ¬ d.Gaussian → ProductEstimate s d (D d))
    (zero : ∀ d, ¬ d.Gaussian → ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖x d i 0‖ ≤ A)
    (step : ∀ d, ¬ d.Gaussian → ∀ i n,
      x d i (n + 1) = D d i n (x d i n) + F d i n)
    (forcing : ∀ d, ¬ d.Gaussian →
      (∀ e, e.Earlier d → UniformRate 1 (x e)) → UniformRate 1 (F d)) :
    ∀ d, UniformRate 1 (x d) := by
  have hρ : s ^ (-(0 : ℝ)) = 1 := by simp
  rw [← hρ] at gauss forcing ⊢
  exact triangularRate hs zero_lt_one gauss prod zero step forcing

/-- Subtraction transports the difference by the first diagonal product.
The error in the diagonal acts on the bounded second trajectory. The
forcing difference can depend on the comparison of all earlier degrees. -/
theorem triangularComparison (hs : 1 < s) (hp : p < 1)
    (gauss : ∀ d, d.Gaussian →
      UniformRate (s ^ (-p)) (fun i n => x d i n - y d i n))
    (prod : ∀ d, ¬ d.Gaussian → ProductEstimate s d (D d))
    (zero : ∀ d, ¬ d.Gaussian → ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖x d i 0 - y d i 0‖ ≤ A)
    (step : ∀ d, ¬ d.Gaussian → ∀ i n,
      x d i (n + 1) = D d i n (x d i n) + F d i n)
    (step' : ∀ d, ¬ d.Gaussian → ∀ i n,
      y d i (n + 1) = D' d i n (y d i n) + F' d i n)
    (bounded : ∀ d, ¬ d.Gaussian → UniformRate 1 (y d))
    (difference : ∀ d, ¬ d.Gaussian → ∃ K : ℝ, 0 ≤ K ∧ ∀ i n v,
      ‖D d i n v - D' d i n v‖ ≤ K * (s ^ (-p)) ^ n * ‖v‖)
    (forcing : ∀ d, ¬ d.Gaussian →
      (∀ e, e.Earlier d → UniformRate (s ^ (-p)) (fun i n => x e i n - y e i n)) →
      UniformRate (s ^ (-p)) (fun i n => F d i n - F' d i n)) :
    ∀ d, UniformRate (s ^ (-p)) (fun i n => x d i n - y d i n) := by
  let G : ∀ d, ι → ℕ → E d := fun d i n =>
    (D d i n (y d i n) - D' d i n (y d i n)) + (F d i n - F' d i n)
  refine triangularRate (E := E) (x := fun d i n => x d i n - y d i n)
    (D := D) (F := G) hs hp gauss prod zero ?_ ?_
  · intro d hd i n
    dsimp only [G]
    rw [step d hd, step' d hd, map_sub, add_sub_add_comm, ← add_assoc, sub_add_sub_cancel]
  · intro d hd earlier
    refine UniformRate.add ?_ (forcing d hd earlier)
    obtain ⟨K, hK, hk⟩ := difference d hd
    obtain ⟨A, hA, ha⟩ := bounded d hd
    have hs₀ : 0 ≤ s := zero_le_one.trans hs.le
    refine ⟨K * A, mul_nonneg hK hA, fun i n => ?_⟩
    have hnorm : ‖y d i n‖ ≤ A := by simpa using ha i n
    calc
      _ ≤ K * (s ^ (-p)) ^ n * ‖y d i n‖ := hk i n _
      _ ≤ K * (s ^ (-p)) ^ n * A := mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg hK (pow_nonneg (Real.rpow_nonneg hs₀ _) n))
      _ = _ := by ring

end Triangular

/-! ## Packaged comparison for use in the coarse density bound -/

/-- The local analytic assumptions required for the two-family iteration.
The index i labels an arbitrary pair of cutoffs. In particular, all
estimates in the fields below must be uniform in that pair. -/
structure ComparisonData (ι : Type*) (J : ℕ) (s p : ℝ) where
  E : Degree J → Type*
  [normed : ∀ d, NormedAddCommGroup (E d)]
  D : ∀ d, ι → ℕ → E d →+ E d
  D' : ∀ d, ι → ℕ → E d →+ E d
  x : ∀ d, ι → ℕ → E d
  y : ∀ d, ι → ℕ → E d
  F : ∀ d, ι → ℕ → E d
  F' : ∀ d, ι → ℕ → E d
  hs : 1 < s
  hp : p < 1
  gauss : ∀ d, d.Gaussian →
    UniformRate (s ^ (-p)) (fun i n => x d i n - y d i n)
  prod : ∀ d, ¬ d.Gaussian → ProductEstimate s d (D d)
  zero : ∀ d, ¬ d.Gaussian → ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖x d i 0 - y d i 0‖ ≤ A
  step : ∀ d, ¬ d.Gaussian → ∀ i n,
    x d i (n + 1) = D d i n (x d i n) + F d i n
  step' : ∀ d, ¬ d.Gaussian → ∀ i n,
    y d i (n + 1) = D' d i n (y d i n) + F' d i n
  bounded : ∀ d, ¬ d.Gaussian → UniformRate 1 (y d)
  difference : ∀ d, ¬ d.Gaussian → ∃ K : ℝ, 0 ≤ K ∧ ∀ i n v,
    ‖D d i n v - D' d i n v‖ ≤ K * (s ^ (-p)) ^ n * ‖v‖
  forcing : ∀ d, ¬ d.Gaussian →
    (∀ e, e.Earlier d → UniformRate (s ^ (-p)) (fun i n => x e i n - y e i n)) →
    UniformRate (s ^ (-p)) (fun i n => F d i n - F' d i n)

attribute [instance] ComparisonData.normed

namespace ComparisonData
variable {ι : Type*} {J : ℕ} {s p : ℝ} (H : ComparisonData ι J s p)

/-- The same comparison constant works for all retained degrees,
cutoff pairs and grouped depths. -/
theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ d i n, ‖H.x d i n - H.y d i n‖ ≤ C * (s ^ (-p)) ^ n := by
  have rates := triangularComparison (E := H.E) (x := H.x) (y := H.y)
    (D := H.D) (D' := H.D') (F := H.F) (F' := H.F')
    H.hs H.hp H.gauss H.prod H.zero H.step H.step' H.bounded H.difference H.forcing
  let A : Degree J → ℝ := fun d => Classical.choose (rates d)
  have hA : ∀ d, 0 ≤ A d := fun d => (Classical.choose_spec (rates d)).1
  letI := Fintype.ofFinite (Degree J)
  refine ⟨1 + ∑ d, A d, add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun d _ => hA d), ?_⟩
  intro d i n
  have hle : A d ≤ ∑ e, A e := single_le_sum (fun e _ => hA e) (mem_univ d)
  exact ((Classical.choose_spec (rates d)).2 i n).trans
    (mul_le_mul_of_nonneg_right (hle.trans (le_add_of_nonneg_left zero_le_one))
      (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans H.hs.le) _) n))

theorem mesh_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ d i n (a : ℝ), 0 < a →
      ‖H.x d i n - H.y d i n‖ ≤ C * (a / (a * s ^ n)) ^ p := by
  obtain ⟨C, hC, bound⟩ := H.uniform
  refine ⟨C, hC, fun d i n a ha => ?_⟩
  rw [← rate_as_mesh_ratio (zero_le_one.trans H.hs.le) ha]
  exact bound d i n

theorem log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ d i n,
      ‖H.x d i n - H.y d i n‖ ≤ C * Real.exp (-p * (n * Real.log s)) := by
  obtain ⟨C, hC, bound⟩ := H.uniform
  refine ⟨C, hC, fun d i n => ?_⟩
  have hs₀ : 0 < s := zero_lt_one.trans H.hs
  have h := bound d i n
  rw [grouped_power hs₀.le, Real.rpow_def_of_pos (pow_pos hs₀ n), Real.log_pow,
    mul_comm _ (-p)] at h
  exact h

end ComparisonData
end KS.Iteration
