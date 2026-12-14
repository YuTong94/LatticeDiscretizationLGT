import KSRefinement.Iteration
import KSRefinement.Compression

/-!
# Uniform bounds on the flat Taylor coefficients in §4.7

The ordering of the inputs to each source is built into its type. An input
contains only strictly earlier degrees. A bound for the source on a ball
of radius R is allowed to grow polynomially with R. The proof chooses
such a radius only after establishing uniformity at the earlier degrees.

The analytic inputs are the Gaussian estimate, the diagonal product
estimate (17), the bound on the initial data and the local source bounds.
They use the flat-field recursion. No bound on a nonzero-background inverse
or on the non-Gaussian trajectories at positive depth is required.
-/

noncomputable section
namespace KS
open Iteration Finset

/-- The available coefficients in the nonlinear term of (15). -/
abbrev EarlierJet (E : Degree 5 → Type) (d : Degree 5) :=
  ∀ e : {e : Degree 5 // e.Earlier d}, E e.val

/-- A family of flat Taylor recursions at one fixed grouping ratio.
The index i may include the volume and both microscopic cutoffs.
The norms of E d are to be taken at one fixed exponential weight. -/
structure JetData (ι : Type) where
  E : Degree 5 → Type
  [normed : ∀ d, NormedAddCommGroup (E d)]
  s : ℝ
  hs : 1 < s
  x : ∀ d, ι → ℕ → E d
  D : ∀ d, ι → ℕ → E d →+ E d
  source : ∀ d, ι → ℕ → EarlierJet E d → E d
  gaussian : ∀ d, d.Gaussian → UniformRate 1 (x d)
  products : ∀ d, ¬ d.Gaussian → ProductEstimate s d (D d)
  initial : ∀ d, ¬ d.Gaussian → ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖x d i 0‖ ≤ A
  step : ∀ d, ¬ d.Gaussian → ∀ i n,
    x d i (n + 1) = D d i n (x d i n) + source d i n (fun e => x e.val i n)
  envelope : ∀ d, ¬ d.Gaussian → ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧
    ∀ i n (z : EarlierJet E d) (R : ℝ), 0 ≤ R → (∀ e, ‖z e‖ ≤ R) →
      ‖source d i n z‖ ≤ A * (1 + R) ^ k

attribute [instance] JetData.normed

namespace JetData
variable {ι : Type} (J : JetData ι)

/-- A finite collection of separate depth-independent estimates gives a
single radius, also when the collection is empty. -/
private theorem finite_radius {α : Type} [Finite α] {E : α → Type}
    [∀ d, NormedAddCommGroup (E d)] {x : ∀ d, ι → ℕ → E d}
    (h : ∀ d, UniformRate 1 (x d)) :
    ∃ R : ℝ, 0 < R ∧ ∀ d i n, ‖x d i n‖ ≤ R := by
  letI := Fintype.ofFinite α
  let A : α → ℝ := fun d => Classical.choose (h d)
  have hA (d) : 0 ≤ A d := (Classical.choose_spec (h d)).1
  refine ⟨1 + ∑ d, A d, add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun d _ => hA d), ?_⟩
  intro d i n
  have hd : ‖x d i n‖ ≤ A d := by
    simpa only [A, one_pow, mul_one] using (Classical.choose_spec (h d)).2 i n
  have hsum : A d ≤ ∑ e, A e := single_le_sum (fun e _ => hA e) (mem_univ d)
  exact hd.trans (hsum.trans (le_add_of_nonneg_left zero_le_one))

/-- The actual forcing in the recursion. -/
def F (d : Degree 5) (i : ι) (n : ℕ) : J.E d :=
  J.source d i n (fun e => J.x e.val i n)

/-- The bound at one degree uses only estimates at strictly smaller rank. -/
theorem forcing (d : Degree 5) (hd : ¬ d.Gaussian)
    (lower : ∀ e, e.Earlier d → UniformRate 1 (J.x e)) :
    UniformRate 1 (J.F d) := by
  obtain ⟨R, hR, h⟩ := finite_radius (α := {e : Degree 5 // e.Earlier d})
    (E := fun e => J.E e.val) (x := fun e => J.x e.val) (fun e => lower e.val e.property)
  obtain ⟨A, k, hA, loc⟩ := J.envelope d hd
  refine ⟨A * (1 + R) ^ k, mul_nonneg hA (pow_nonneg (add_nonneg zero_le_one hR.le) _), ?_⟩
  intro i n
  rw [one_pow, mul_one]
  exact loc i n _ R hR.le (fun e => h e i n)

theorem bound (d : Degree 5) : UniformRate 1 (J.x d) :=
  triangularBound (E := J.E) (x := J.x) (D := J.D) (F := J.F) J.hs J.gaussian
    J.products J.initial J.step J.forcing d

/-- The radius can be fixed before choosing a family member or a depth. -/
theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ d i n, ‖J.x d i n‖ ≤ C :=
  finite_radius J.bound

/-- Sum of the norms of all Taylor coefficients at a level. -/
def size (i : ι) (n : ℕ) : ℝ :=
  letI := Fintype.ofFinite (Degree 5)
  ∑ d, ‖J.x d i n‖

theorem size_nonneg (i : ι) (n : ℕ) : 0 ≤ J.size i n :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem le_size (d : Degree 5) (i : ι) (n : ℕ) : ‖J.x d i n‖ ≤ J.size i n := by
  letI := Fintype.ofFinite (Degree 5)
  exact single_le_sum (f := fun e => ‖J.x e i n‖) (fun e _ => norm_nonneg _) (mem_univ d)

/-- The sum, and hence every individual coefficient, has a common bound. -/
theorem uniform_sum : ∃ C : ℝ, 0 < C ∧ ∀ i n, J.size i n ≤ C := by
  letI := Fintype.ofFinite (Degree 5)
  obtain ⟨A, hA, h⟩ := J.uniform
  refine ⟨1 + ∑ _d : Degree 5, A, add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun _ _ => hA.le), fun i n => ?_⟩
  exact (sum_le_sum fun d _ => h d i n).trans (le_add_of_nonneg_left zero_le_one)

/-- The polynomial envelope of any subsequent local estimate can now be
bounded before selecting the cutoff, depth or local background. -/
theorem uniform_polynomial {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i n, A * (1 + J.size i n) ^ k ≤ C := by
  obtain ⟨R, hR, h⟩ := J.uniform_sum
  refine ⟨1 + A * (1 + R) ^ k, add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hA (pow_nonneg (add_nonneg zero_le_one hR.le) _)), fun i n => ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg zero_le_one (J.size_nonneg i n)) (add_le_add_left (h i n) 1) k) hA)
      (le_add_of_nonneg_left zero_le_one)

end JetData

/-! ## From the leg estimate to the diagonal-product bound -/

/-- The coefficient mass f(r) groups all input terms with maximal leg
distance r. The first sum implements (3). The second estimate is the
radius-resolved bound after applying (16) to the legs, before absorbing
the polynomial or counting powers of the refinement factor. -/
def RadialProduct {ι E : Type} [NormedAddCommGroup E] (s μ : ℝ)
    (d : Degree 5) (D : ι → ℕ → E →+ E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i m n, m < n → ∀ v,
    let N := s ^ (n - m)
    ∃ f : ℕ → ℝ, (∀ r, 0 ≤ f r) ∧
      Summable (fun r : ℕ => Real.exp (μ * (r:ℝ)) * f r) ∧
      (∑' r : ℕ, Real.exp (μ * (r:ℝ)) * f r) ≤ ‖v‖ ∧
      ‖evolution (D i) m n v‖ ≤
        C * (N ^ 3 * N ^ ((1:ℝ) - d.ell) * (N ^ (-2:ℝ)) ^ d.k) *
        ∑' r : ℕ, (1 + (r:ℝ)) ^ (2*d.k) * Real.exp (μ * (r:ℝ) / N) * f r

/-- The ratio N ≥ 2 leaves at least half the exponential weight available
to absorb the polynomial loss, regardless of the number of grouped steps. -/
theorem RadialProduct.productEstimate {ι E : Type} [NormedAddCommGroup E]
    {s μ : ℝ} {d : Degree 5} {D : ι → ℕ → E →+ E} (hs : 2 ≤ s) (hμ : 0 < μ)
    (h : RadialProduct s μ d D) : ProductEstimate s d D := by
  obtain ⟨C, hC, bound⟩ := h
  obtain ⟨A, hA, reserve⟩ :=
    Compression.reserve (2*d.k) hμ (show (4 : ℝ) < 8 by norm_num) 0
  refine ⟨1 + C * A, add_nonneg zero_le_one (mul_nonneg hC hA.le), ?_⟩
  intro i m n hmn v
  rcases hmn.eq_or_lt with he | hl
  · subst n
    simp only [evolution_self, Nat.sub_self, pow_zero, Real.one_rpow, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (mul_nonneg hC hA.le))
  let N := s ^ (n - m)
  have hN : 2 ≤ N := hs.trans (le_self_pow₀ (one_le_two.trans hs) (by omega : n - m ≠ 0))
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_two hN
  obtain ⟨f, hf, hsum, hnorm, he⟩ := bound i m n hl v
  let g := fun r : ℕ => (1 + (r:ℝ)) ^ (2*d.k) * Real.exp (μ * (r:ℝ) / N) * f r
  have hpoint (r : ℕ) : g r ≤ A * (Real.exp (μ * (r:ℝ)) * f r) := by
    have harg : μ * r / N ≤ 2 * μ * (2 * r / 8 + 0) := by
      have hz : 0 ≤ μ * r := mul_nonneg hμ.le (Nat.cast_nonneg _)
      exact (div_le_div_of_nonneg_left hz zero_lt_two hN).trans_eq (by ring)
    rw [← mul_assoc A]
    apply mul_le_mul_of_nonneg_right _ (hf r)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
      (pow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) _)).trans
      (reserve _ (Nat.cast_nonneg _))
  have hmajor := hsum.mul_left A
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun r => mul_nonneg (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) _)
      (Real.exp_pos _).le) (hf r)) hpoint hmajor
  have hg' : ∑' r : ℕ, g r ≤ A * ‖v‖ := by
    refine (hg.tsum_le_tsum hpoint hmajor).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hnorm hA.le
  rw [d.scaling_identity hN'] at he
  have hp := Real.rpow_nonneg hN'.le d.exponent
  calc
    _ ≤ C * N ^ d.exponent * ∑' r : ℕ, g r := he
    _ ≤ C * N ^ d.exponent * (A * ‖v‖) :=
      mul_le_mul_of_nonneg_left hg' (mul_nonneg hC hp)
    _ = C * A * N ^ d.exponent * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp) (norm_nonneg _)

end KS
