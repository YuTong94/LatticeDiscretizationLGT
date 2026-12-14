import KSRefinement.Conjugation
import KSRefinement.Invertible
import KSRefinement.Locality
import KSRefinement.TorusGrowth

/-!
# Uniform exponential bounds for inverse Hessians and positive resolvents

The shift u ranges over [0,∞). All exponents are chosen independently of u,
the number of lattice cells, and the refinement depth. No estimate on an
inverse is assumed.
-/
noncomputable section
namespace KS.Decay
open Real Finset
open scoped Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {g μ C q u : ℝ}
  {H : Matrix X X ℝ}

omit [DecidableEq X] in
private theorem le_mass (v : X → ℝ) (i : X) : (v i)^2 ≤ mass v :=
  Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

omit [DecidableEq X] in
/-- Test the coercivity estimate on one solution of A v = e_z. -/
theorem column_le {v : X → ℝ} {z : X} (hg : 0 < g)
    (h : g * mass v ≤ v z) (i : X) : |v i| ≤ 1/g := by
  have hz : v z ≤ 1/g := by
    rw [le_div_iff₀ hg]
    by_contra! hh
    have hp : 0 < v z := pos_of_mul_pos_left (by linarith : 0 < v z * g) hg.le
    have he := mul_lt_mul_of_pos_right hh hp
    nlinarith [mul_le_mul_of_nonneg_left (le_mass v z) hg.le]
  have hu : g * (v i)^2 ≤ 1/g :=
    (mul_le_mul_of_nonneg_left (le_mass v i) hg.le).trans (h.trans hz)
  have hs : (|v i| * g)^2 ≤ 1 := by
    rw [mul_pow, sq_abs]
    nlinarith [(le_div_iff₀ hg).mp hu]
  rw [le_div_iff₀ hg]
  nlinarith [sq_nonneg (|v i| * g - 1)]

variable [PseudoMetricSpace X]

/-- For D centered at z, the weighted inverse column solves (D H D⁻¹)v=e_z. -/
theorem weighted_column (A : Matrix X X ℝ) (hA : A * A⁻¹ = 1) (θ : ℝ) (z : X) :
    let v := fun i => exp (θ * dist i z) * A⁻¹ i z
    quad (twist A θ z) v = v z := by
  intro v
  have h (i : X) : (twist A θ z *ᵥ v) i = if i = z then 1 else 0 := by
    calc
      _ = exp (θ * dist i z) * (A * A⁻¹) i z := by
        rw [Matrix.mul_apply, mul_sum]
        unfold Matrix.mulVec dotProduct
        apply sum_congr rfl
        intro j _
        dsimp only [twist, Matrix.of_apply, v]
        rw [show ∀ a b c d : ℝ, a * b * (c * d) = (b*c) * (a*d) from
          fun a b c d => by ring, ← exp_add, sub_add_cancel]
      _ = _ := by
        rw [hA, Matrix.one_apply]
        by_cases hi : i = z <;> simp [hi]
  rw [quad_as_mulVec]
  simp [h]

/-- The admissible twist keeps half of the original gap. -/
theorem pointwise_resolvent (gap : Gap g H) (hg : 0 < g)
    (symm : ∀ i j, H i j = H j i) (rows : Rows μ C H)
    (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hq' : q ≤ 1) (hsmall : q*C ≤ g/2)
    (hu : 0 ≤ u) (i j : X) :
    |(shift H u)⁻¹ i j| ≤ 1 / (g/2 + u) * exp (-(q*μ) * dist i j) := by
  let v := fun x => exp (q*μ * dist x j) * (shift H u)⁻¹ x j
  have h := ((gap.twisted symm rows hμ hq hq' j).shifted u) v
  rw [← twist_shift, weighted_column _ ((gap.shifted u).mul_inv (by linarith))] at h
  have hm : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _
  have hv : (g/2 + u) * mass v ≤ v j :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : g/2 + u ≤ g - q*C + u) hm) h
  have hi := column_le (by linarith : 0 < g/2+u) hv i
  dsimp [v] at hi
  rw [abs_mul, abs_of_pos (exp_pos _), mul_comm] at hi
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact hi

/-- Summability of the geometry at half the twist converts pointwise
bounds to a weighted row norm at the same half-rate. -/
theorem resolvent_rows {V : ℝ} (gap : Gap g H) (hg : 0 < g)
    (symm : ∀ i j, H i j = H j i) (rows : Rows μ C H)
    (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hq' : q ≤ 1) (hsmall : q*C ≤ g/2)
    (growth : ∀ i : X, ∑ j, exp (-(q*μ/2) * dist i j) ≤ V)
    (hu : 0 ≤ u) : Rows (q*μ/2) (V / (g/2 + u)) (shift H u)⁻¹ := by
  intro i
  have hd : 0 < g/2+u := by linarith
  calc
    _ ≤ ∑ j, exp (-(q*μ/2) * dist i j) * (g/2 + u)⁻¹ := by
      refine sum_le_sum fun j _ => ?_
      apply (mul_le_mul_of_nonneg_left
        (pointwise_resolvent gap hg symm rows hμ hq hq' hsmall hu i j) (exp_pos _).le).trans
      rw [one_div, mul_comm (g/2+u)⁻¹, ← mul_assoc, ← exp_add,
        show q*μ/2 * dist i j + -(q*μ)*dist i j = -(q*μ/2)*dist i j by ring]
    _ ≤ _ := by
      rw [← sum_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (growth i) (inv_nonneg.mpr hd.le)

theorem choose_fraction (hg : 0 < g) (C : ℝ) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ q*C ≤ g/2 := by
  have hc : 0 < |C|+1 := by positivity
  refine ⟨min 1 (g/2 / (|C|+1)), lt_min one_pos (by positivity), min_le_left .., ?_⟩
  have h := (le_div_iff₀ hc).mp (min_le_right 1 (g/2 / (|C|+1)))
  exact le_trans (mul_le_mul_of_nonneg_left
    (by linarith [le_abs_self C] : C ≤ |C|+1) (by positivity)) h

/-- A genuine inverse and a positive family of resolvents. -/
def Controlled (η V g : ℝ) (H : Matrix X X ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u →
    shift H u * (shift H u)⁻¹ = 1 ∧ (shift H u)⁻¹ * shift H u = 1 ∧
    Rows η (V / (g/2+u)) (shift H u)⁻¹

theorem Controlled.at_zero {η V : ℝ} (h : Controlled η V g H) :
    H * H⁻¹ = 1 ∧ H⁻¹ * H = 1 ∧ Rows η (V / (g/2)) H⁻¹ := by
  simpa [shift] using h 0 le_rfl

/-- Package the derived estimate for use with connected contractions. -/
def Controlled.row {η V : ℝ} (h : Controlled η V g H)
    (hV : 0 < V) (hg : 0 < g) : KS.Locality.Row X X η where
  value i j := H⁻¹ i j
  length := dist
  cost := V/(g/2)
  nonneg := by positivity
  bound := h.at_zero.2.2

/-- The same rate and numerator work for all three side counts and all
symmetric real matrices meeting the forward estimates. -/
theorem all_tori (L : Type) [Fintype L] [DecidableEq L] (hg : 0 < g)
    (hμ : 0 < μ) (C : ℝ) :
    ∃ η V : ℝ, 0 < η ∧ η ≤ μ/2 ∧ 0 < V ∧
      ∀ (n m k : ℕ) [NeZero n] [NeZero m] [NeZero k]
        (H : Matrix (TorusIndex n m k L) (TorusIndex n m k L) ℝ),
        (∀ i j, H i j = H j i) → Gap g H → Rows μ C H → Controlled η V g H := by
  obtain ⟨q, hq, hq', hs⟩ := choose_fraction hg C
  have hη : 0 < q*μ/2 := by positivity
  obtain ⟨V, hV, hvol⟩ := torus_growth L hη
  refine ⟨q*μ/2, V, hη, by nlinarith, hV, ?_⟩
  intro n m k _ _ _ H symm gap rows u hu
  exact ⟨(gap.shifted u).mul_inv (by linarith), (gap.shifted u).inv_mul (by linarith),
    resolvent_rows gap hg symm rows hμ.le hq.le hq' hs (hvol n m k) hu⟩

end KS.Decay
