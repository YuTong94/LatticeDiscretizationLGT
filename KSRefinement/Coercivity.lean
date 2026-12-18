import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5. From local curl extraction to coercivity

The finite types P and Y index plaquettes and roots. Neighborhood incidence
can have multiplicities, including those due to lifts through a period.
The radius of the lifted neighborhoods is unbounded. The vector space of
axial coordinates may itself be infinite dimensional.

The geometric inputs are the local curl estimate (E), color invariance,
the local quadratic error obtained from (F) and the exponential kernel,
and the row and column counts. The final absorption and all summations
are proved below. The proof does not assume a global small gauge.
-/

noncomputable section
open Finset
namespace KS.Coercivity

/-! ## The weighted circulation estimate used in (E) -/

/-- Fine circulations have weights of total mass n² and size at most 1/n.
Their weighted sum has squared norm bounded by n times the fine energy. -/
theorem circulation {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℝ} (hn : 0 < n) (w : I → ℝ) (u : I → V)
    (hw : ∀ i, 0 ≤ w i) (hmax : ∀ i, w i ≤ 1 / n) (htot : ∑ i, w i = n ^ 2) :
    ‖∑ i, w i • u i‖ ^ 2 ≤ n * ∑ i, ‖u i‖ ^ 2 := by
  have ht : ‖∑ i, w i • u i‖ ≤ ∑ i, w i * ‖u i‖ := by
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun i _ => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
  calc
    _ ≤ (∑ i, w i * ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht _
    _ ≤ (∑ i, w i) * ∑ i, w i * ‖u i‖ ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
        (fun i _ => by exact le_of_eq (by ring))
    _ ≤ n ^ 2 * ((1 / n) * ∑ i, ‖u i‖ ^ 2) := by
      rw [htot]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, sq n, mul_assoc n n (1 / n), mul_one_div, div_self hn.ne', mul_one]

/-! ## Summation over unwrapped neighborhoods -/

variable {P Y : Type*} [Fintype P] [Fintype Y]

/-- The column bound counts how often a fixed input is used. -/
theorem sum_kernel {M : ℝ} {A : P → Y → ℝ} {u : Y → ℝ}
    (hcol : ∀ y, ∑ p, A p y ≤ M) (hu : ∀ y, 0 ≤ u y) :
    (∑ p, ∑ y, A p y * u y) ≤ M * ∑ y, u y := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro y _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol y) (hu y)

/-- Radius d+1 shifts the exponential by a constant that can be included
in the coefficient bound. -/
def weight (μ : ℝ) (k d : ℕ) : ℝ :=
  ((d : ℝ) + 1) ^ k * Real.exp (-μ * ((d : ℝ) + 1))

theorem weight_nonneg (μ : ℝ) (k d : ℕ) : 0 ≤ weight μ k d :=
  mul_nonneg (pow_nonneg (add_nonneg (Nat.cast_nonneg d) zero_le_one) k) (Real.exp_pos _).le

theorem weight_summable {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    Summable (weight μ k) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul k hμ)
  simpa only [Nat.cast_add, Nat.cast_one, weight] using! h

def radial (μ : ℝ) (B : ℕ → P → P → ℝ) (w : P → ℝ) (p : P) : ℝ :=
  ∑' d, weight μ 12 d * ∑ q, B d p q * w q

/-- K includes the volume constant and the constant in the local estimate. -/
def radialCost (μ K : ℝ) : ℝ := (∑' d, weight μ 15 d) * K

theorem radial_nonneg {B : ℕ → P → P → ℝ} {w : P → ℝ} {μ : ℝ}
    (hB : ∀ d p q, 0 ≤ B d p q) (hw : ∀ q, 0 ≤ w q) (p : P) :
    0 ≤ radial μ B w p :=
  tsum_nonneg fun d => mul_nonneg (weight_nonneg μ 12 d)
    (sum_nonneg fun q _ => mul_nonneg (hB d p q) (hw q))

/-- The error carries twelve powers of the radius and a given plaquette
occurs at most K(d+1)³ times. The resulting fifteenth moment is summable. -/
theorem radial_sum {B : ℕ → P → P → ℝ} {w : P → ℝ} {μ K : ℝ}
    (hμ : 0 < μ) (hB : ∀ d p q, 0 ≤ B d p q)
    (hcount : ∀ d q, ∑ p, B d p q ≤ K * ((d : ℝ) + 1) ^ 3)
    (hw : ∀ q, 0 ≤ w q) :
    ∑ p, radial μ B w p ≤ radialCost μ K * ∑ q, w q := by
  let f (p : P) (d : ℕ) := weight μ 12 d * ∑ q, B d p q * w q
  have hpos : ∀ p d, 0 ≤ f p d := fun p d => mul_nonneg (weight_nonneg μ 12 d)
    (sum_nonneg fun q _ => mul_nonneg (hB d p q) (hw q))
  have hsum (d : ℕ) : ∑ p, f p d ≤ weight μ 15 d * (K * ∑ q, w q) := by
    unfold f
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (sum_kernel (hcount d) hw)
      (weight_nonneg μ 12 d)).trans_eq
    unfold weight
    ring
  have hmajor := (weight_summable hμ 15).mul_right (K * ∑ q, w q)
  have hpart (p : P) (_ : p ∈ univ) : Summable (f p) :=
    Summable.of_nonneg_of_le (hpos p) (fun d =>
      (single_le_sum (f := fun p => f p d) (fun p _ => hpos p d) (mem_univ p)).trans
        (hsum d)) hmajor
  have hall : Summable (fun d => ∑ p, f p d) :=
    Summable.of_nonneg_of_le (fun d => sum_nonneg fun p _ => hpos p d) hsum hmajor
  have h := hall.tsum_le_tsum hsum hmajor
  rw [Summable.tsum_finsetSum hpart, tsum_mul_right, ← mul_assoc] at h
  exact h

/-! ## Positive rooted bilinear forms -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

structure PositiveForm (E : Type*) [AddCommGroup E] [Module ℝ E] where
  pairing : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  pos : ∀ x, 0 ≤ pairing x x

def PositiveForm.energy (F : PositiveForm E) (x : E) : ℝ := F.pairing x x

theorem PositiveForm.split (F : PositiveForm E) (z u : E) :
    F.energy z ≤ 2 * F.energy u + 2 * F.energy (z - u) := by
  have hp := F.pos (z - u - u)
  unfold energy
  simp only [map_sub, LinearMap.sub_apply] at hp ⊢
  linarith

/-- Transfer the local bound to the coordinates at each neighboring root.
Here u y is the coordinate at y transported to the frame of the plaquette,
and z y is its linear reconstruction from the plaquette's own frame. -/
theorem local_transfer {C M r w : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (F : Y → PositiveForm E) (χ z u : Y → E) (A : Y → ℝ)
    (hA : ∀ y, 0 ≤ A y) (hrow : ∑ y, A y ≤ M)
    (extract : w ≤ C * ∑ y, A y * (F y).energy (z y))
    (rotate : ∀ y, 0 < A y → (F y).energy (u y) = (F y).energy (χ y))
    (err : ∀ y, 0 < A y → (F y).energy (z y - u y) ≤ r) :
    w ≤ 2 * C * ((∑ y, A y * (F y).energy (χ y)) + M * r) := by
  have hpoint (y : Y) :
      A y * (F y).energy (z y) ≤ 2 * (A y * (F y).energy (χ y)) + A y * (2 * r) := by
    rcases (hA y).eq_or_lt with hy | hy
    · simp [← hy]
    have he := (F y).split (z y) (u y)
    rw [rotate y hy] at he
    have hb := he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (err y hy) zero_le_two))
    exact (mul_le_mul_of_nonneg_left hb hy.le).trans_eq (by ring)
  refine extract.trans ?_
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun y _ => hpoint y)) hC).trans
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hrow (mul_nonneg zero_le_two hr))) hC).trans_eq
  ring

/-- Form (D). The rows and columns of A encode the bounded neighborhood
in (E). B counts the larger neighborhoods in the squared remainder from
(F). The hypothesis small can be met with a volume-independent cutoff
when C, M, K and the positive decay exponent μ are fixed. -/
theorem coercivity {C M K μ δ : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hμ : 0 < μ)
    (F : Y → PositiveForm E) (χ : Y → E) (z u : P → Y → E)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (A : P → Y → ℝ) (hA : ∀ p y, 0 ≤ A p y)
    (hrow : ∀ p, ∑ y, A p y ≤ M) (hcol : ∀ y, ∑ p, A p y ≤ M)
    (B : ℕ → P → P → ℝ) (hB : ∀ d p q, 0 ≤ B d p q)
    (hcount : ∀ d q, ∑ p, B d p q ≤ K * ((d : ℝ) + 1) ^ 3)
    (extract : ∀ p, w p ≤ C * ∑ y, A p y * (F y).energy (z p y))
    (rotate : ∀ p y, 0 < A p y → (F y).energy (u p y) = (F y).energy (χ y))
    (err : ∀ p y, 0 < A p y →
      (F y).energy (z p y - u p y) ≤ δ ^ 2 * radial μ B w p)
    (small : 2 * C * M * δ ^ 2 * radialCost μ K ≤ 1 / 2) :
    ∑ p, w p ≤ 4 * C * M * ∑ y, (F y).energy (χ y) := by
  have hlocal := fun p => local_transfer hC
    (mul_nonneg (sq_nonneg δ) (radial_nonneg hB hw p)) F χ (z p) (u p) (A p)
    (hA p) (hrow p) (extract p) (rotate p) (err p)
  have htotal := sum_le_sum (s := univ) (fun p _ => hlocal p)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at htotal
  have hmain := sum_kernel (u := fun y => (F y).energy (χ y)) hcol
    (fun y => (F y).pos (χ y))
  have htail := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (radial_sum hμ hB hcount hw) (sq_nonneg δ)) hM
  have hu := htotal.trans (mul_le_mul_of_nonneg_left (add_le_add hmain htail)
    (mul_nonneg zero_le_two hC))
  have he := mul_le_mul_of_nonneg_right small (sum_nonneg (s := univ) (fun p _ => hw p))
  linarith

/-- A perturbation with sufficiently small relative size preserves the
bound. This applies to the sum of all retained higher classical tensors. -/
theorem absorb_higher {W Q R C : ℝ} (hC : 0 ≤ C)
    (hQ : W ≤ C * Q) (hR : C * |R| ≤ W / 2) :
    W ≤ 2 * C * (Q + R) := by
  have := mul_le_mul_of_nonneg_left (neg_le_abs R) hC
  linarith


/-! ## Normalization in (R) -/

open MeasureTheory

/-- The actual regular density f may have total mass strictly below one
and vanish off the regular domain. Its log differs from -A there by the
scalar c and a remainder of size ε. The upper action bound B on a trial
set of mass at least exp(-L) controls the unknown normalization. The lower
action bound α W - H then controls the exponential moment. -/
theorem regular_moment {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsProbabilityMeasure ρ] {f A W : X → ℝ} {α B H L c ε : ℝ} {U : Set X}
    (hf : ∀ x, 0 ≤ f x) (hi : Integrable f ρ) (hm : (∫ x, f x ∂ρ) ≤ 1)
    (hU : MeasurableSet U) (hvol : Real.exp (-L) ≤ ρ.real U)
    (trial : ∀ x ∈ U, A x ≤ B)
    (lower : ∀ x ∈ U, Real.exp (c - ε - A x) ≤ f x)
    (upper : ∀ x, f x ≤ Real.exp (c + ε - A x))
    (coercive : ∀ x, 0 < f x → α * W x - H ≤ A x)
    (hint : Integrable (fun x => Real.exp (α * W x) * f x) ρ) :
    (∫ x, Real.exp (α * W x) * f x ∂ρ) ≤ Real.exp (L + B + H + 2 * ε) := by
  have hconst := (integrable_const (μ := ρ) (Real.exp (c - ε - B))).integrableOn
    (s := U)
  have hl := setIntegral_mono_on hconst hi.integrableOn hU (fun x hx =>
    (Real.exp_le_exp.mpr (sub_le_sub_left (trial x hx) _)).trans (lower x hx))
  rw [setIntegral_const, smul_eq_mul] at hl
  have hbound := (mul_le_mul_of_nonneg_right hvol (Real.exp_pos _).le).trans
    (hl.trans ((setIntegral_le_integral hi (ae_of_all _ hf)).trans hm))
  rw [← Real.exp_add, Real.exp_le_one_iff] at hbound
  have hup (x : X) : Real.exp (α * W x) * f x ≤ Real.exp (L + B + H + 2 * ε) := by
    rcases (hf x).eq_or_lt with hx | hx
    · rw [← hx, mul_zero]
      exact (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left (upper x) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [coercive x hx]
  have ht := integral_mono hint (integrable_const (Real.exp (L + B + H + 2 * ε))) hup
  simpa only [integral_const, probReal_univ, one_smul] using ht

end KS.Coercivity
