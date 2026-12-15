import KSRefinement.ShellIdentification

/-!
# Finite formula for the intrinsic shell coefficients

Extract terms of exactly the desired order from the connected contractions.
The thermodynamic integral contributes the reciprocal of the number of
vertices, with sign alternating in the number of attached vertices.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Finset
open scoped NNReal

variable {J : Type} [Fintype J] [DecidableEq J]
  {v : ℕ → Row J → ℝ} {F : Row J → ℝ} {L n k r : ℕ} {C D : ℝ}

namespace PairWord

def term (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (m : ℕ) (w : PairWord J L n)
    (d : ℕ) (u : ℝ) : ℝ :=
  if d = m + degree w then (-u)^attachments w * act v F w 0 else 0

omit [Fintype J] in
theorem term_continuous (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (m : ℕ)
    (w : PairWord J L n) (d : ℕ) : Continuous (term v F m w d) := by
  unfold term
  split <;> fun_prop

def series (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (L k m d : ℕ) (u : ℝ) :=
  ∑ n ∈ range k, ∑ w : PairWord J L n, term v F m w d u

theorem level_rep (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (L k m n : ℕ) :
    CoefficientSeries k (fun u t => (t:ℝ)^m * level v F L n u t)
      (fun d u => ∑ w : PairWord J L n, term v F m w d u) := by
  refine CoefficientSeries.congr (CoefficientSeries.sum univ
    (f := fun w : PairWord J L n => fun u t =>
      (t:ℝ)^(m + degree w) * ((-u)^attachments w * act v F w 0))
    (a := term v F m) (fun w _ => CoefficientSeries.monoTerm _ _ (by fun_prop))) ?_
  intro u t _
  rw [level,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  dsimp only
  rw [pow_add]
  ring

theorem residual_rep (h : Perturbation v L r C D) (hf : RegularTest (2*k) F)
    (hk : 2*k ≤ r+1) (m : ℕ) :
    CoefficientSeries k (fun u t => (t:ℝ)^m * residual v F L k u t) (fun _ _ => 0) := by
  have hw (w : PairWord J L k) : RegularTest 0 (act v F w) := regular h hf hk w
  refine CoefficientSeries.small (C := ∑ w, (hw w).choose) fun u hu t _ ht => ?_
  rw [residual,mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg hu.1,abs_of_nonneg t.coe_nonneg]
  have he := (hw w).expect_le (V := potential v L) (h.bounded t) u
  have hu0 := hu.1
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ t.coe_nonneg ht)).trans ?_
  rw [mul_comm ((hw w).choose)]
  exact mul_le_mul ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu.1 hu.2)).trans
    (pow_le_pow_of_le_one t.coe_nonneg ht (length_le w))) he (abs_nonneg _) (by positivity)

theorem represents (h : Perturbation v L r C D) (hf : RegularTest (2*k) F)
    (hk : 2*k ≤ r+1) (m : ℕ) :
    CoefficientSeries k (fun u t => (t:ℝ)^m * expect (potential v L) F u t) (series v F L k m) := by
  have ha := CoefficientSeries.sum (range k)
    (f := fun n u t => (t:ℝ)^m * level v F L n u t)
    (a := fun n d u => ∑ w : PairWord J L n, term v F m w d u)
    (fun n _ => level_rep v F L k m n)
  have he := ha.add (residual_rep h hf hk m)
  simp only [add_zero] at he
  refine he.congr fun u t ht => ?_
  rw [expand h hf hk ht,mul_add,mul_sum]

/-- The signed numerical factor of a word with the specified number of attachments. -/
def factor (a : ℕ) : ℝ := (-1:ℝ)^a * ((a:ℝ)+1)⁻¹

def contribution (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (m : ℕ) (w : PairWord J L n)
    (d : ℕ) : ℝ :=
  if d = m + degree w then factor (attachments w) * act v F w 0 else 0

omit [Fintype J] in
theorem term_integral (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (m : ℕ)
    (w : PairWord J L n) (d : ℕ) :
    (∫ u in (0:ℝ)..1, term v F m w d u) = contribution v F m w d := by
  by_cases hd : d = m + degree w
  · have he (u : ℝ) : (-u)^attachments w = (-1:ℝ)^attachments w * u^attachments w := by
      rw [← mul_pow,neg_one_mul]
    have eq : term v F m w d = fun u =>
        ((-1:ℝ)^attachments w * u^attachments w) * act v F w 0 := by
      funext u
      rw [term,if_pos hd,he]
    rw [eq,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_pow]
    simp [contribution,hd,factor]
  · simp [term,contribution,hd]

end PairWord

open PairWord

theorem PairWord.series_integral (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (L k m d : ℕ) :
    (∫ u in (0:ℝ)..1, series v F L k m d u) =
      ∑ n ∈ range k, ∑ w : PairWord J L n, contribution v F m w d := by
  unfold series
  have hc (n : ℕ) : Continuous fun u => ∑ w : PairWord J L n, term v F m w d u :=
    continuous_finset_sum _ fun w _ => term_continuous _ _ _ _ _
  rw [intervalIntegral.integral_finset_sum (fun n _ => (hc n).intervalIntegrable _ _)]
  refine sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_finset_sum
    (fun w _ => (term_continuous v F m w d).intervalIntegrable _ _)]
  exact sum_congr rfl fun w _ => term_integral _ _ _ _ _

theorem Perturbation.represents (h : Perturbation v L r C D) (hk : 2*k ≤ r+1) :
    CoefficientSeries k (fun u t => expect (potential v L) (potential v L t) u t)
      (fun d u => ∑ m ∈ range L, series v (v m) L k m d u) := by
  refine CoefficientSeries.congr (CoefficientSeries.sum (range L)
    (f := fun m u t => (t:ℝ)^m * expect (potential v L) (v m) u t)
    (a := fun m => series v (v m) L k m)
    (fun m hm => PairWord.represents h ((h.terms m hm).test.lower hk) hk m)) ?_
  intro u t _
  haveI := (h.bounded t).prob (law J t) u
  have hi (m : ℕ) (hm : m ∈ range L) :
      Integrable (fun x => (t:ℝ)^m * v m x) (tilt (law J t) (potential v L t) u) :=
    ((h.terms m hm).test.integrable _).const_mul _
  change _ = ∫ x, ∑ m ∈ range L, (t:ℝ)^m * v m x ∂tilt (law J t) (potential v L t) u
  rw [integral_finset_sum _ hi]
  simp only [integral_const_mul,expect]

theorem Perturbation.formula (h : Perturbation v L r C D) (hk : 2*(k+1) ≤ r+1)
    (d : ℕ) (hd : d ≤ k) :
    coefficient k (freeEnergy (potential v L)) d =
      ∑ m ∈ range L, ∑ n ∈ range (k+1), ∑ w : PairWord J L n, contribution v (v m) m w d := by
  have hi := h.represents hk
  rw [hi.identify (fun t _ => (h.bounded t).continuous_energy _)
    (E := freeEnergy (potential v L)) (fun t => thermodynamic (h.bounded t) _) d hd]
  have hc (m : ℕ) (hm : m ∈ range L) : Continuous (series v (v m) L (k+1) m d) :=
    (PairWord.represents h ((h.terms m hm).test.lower hk) hk m).1 d
  rw [intervalIntegral.integral_finset_sum (fun m hm => (hc m hm).intervalIntegrable _ _)]
  exact sum_congr rfl fun m _ => series_integral _ _ _ _ _ _

theorem Perturbation.loop_formula (h : Perturbation v 5 9 C D) (d : ℕ) (hd : d ≤ 4) :
    loopCoeffs v d =
      ∑ m ∈ range 5, ∑ n ∈ range 5, ∑ w : PairWord J 5 n, contribution v (v m) m w d :=
  h.formula (by decide) d hd

end KS.Shell
