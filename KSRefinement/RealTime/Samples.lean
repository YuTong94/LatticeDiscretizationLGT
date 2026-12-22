import KSRefinement.RealTime.Continuation
import KSRefinement.Comparison

/-!
# Scalar correlations under a positive time lattice law

The central cut is at time zero. The two sides use opposite signs for
time offsets. Telescoping costs only the sum over the chosen positions,
independently of the size of the grid.
-/
noncomputable section
namespace KS.RealTime
open Real MeasureTheory
open scoped InnerProductSpace

variable {α X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

structure Samples (α X : Type) [MeasurableSpace X] where
  read : α → ℤ → X → ℝ
  meas : ∀ a t, Measurable (read a t)
  unit : ∀ a t x, |read a t x| ≤ 1

namespace Samples
variable (F : Samples α X)

def side (s : ℤ) : EndList α → ℤ → X → ℝ
  | [], _, _ => 1
  | (a,j)::l, t, x => F.read a (t+s*j) x * side s l (t+s*j) x

def test (l r : EndList α) (x : X) := F.side (-1) l 0 x * F.side 1 r 0 x

def expect (μ : Measure X) (l r : EndList α) := ∫ x, F.test l r x ∂μ

theorem side_unit (s : ℤ) (l : EndList α) (t : ℤ) (x : X) : |F.side s l t x| ≤ 1 := by
  induction l generalizing t with
  | nil => simp [side]
  | cons p l ih =>
    rw [side,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (F.unit _ _ _)).trans (ih _)

theorem side_meas (s : ℤ) (l : EndList α) (t : ℤ) : Measurable (F.side s l t) := by
  induction l generalizing t with
  | nil => exact measurable_const
  | cons p l ih => exact (F.meas _ _).mul (ih _)

theorem test_unit (l r : EndList α) (x : X) : |F.test l r x| ≤ 1 := by
  rw [test,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (F.side_unit ..)).trans (F.side_unit ..)

theorem test_meas (l r : EndList α) : Measurable (F.test l r) :=
  (F.side_meas ..).mul (F.side_meas ..)

theorem test_integrable (μ : Measure X) [IsFiniteMeasure μ] (l r : EndList α) :
    Integrable (F.test l r) μ :=
  Comparison.integrable_unit μ (F.test_meas l r) (F.test_unit l r)

theorem expect_unit (μ : Measure X) [IsProbabilityMeasure μ] (l r : EndList α) :
    |F.expect μ l r| ≤ 1 := by
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (F.test_integrable μ l r).abs (integrable_const (1:ℝ))
      (F.test_unit l r)).trans_eq (by simp))

variable {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem product_gap {f g h k : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ) (h₁ : ∀ x, |g x| ≤ 1)
    (h₂ : ∀ x, |h x| ≤ 1) :
    (∫ x, |f x*g x - h x*k x| ∂μ) ≤
      (∫ x, |f x-h x| ∂μ) + (∫ x, |g x-k x| ∂μ) := by
  have hfg := hf.mul_bdd (c := 1) hg.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa using h₁ x))
  have hhk := hk.bdd_mul (c := 1) hh.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa using h₂ x))
  refine le_trans ?_ (integral_add (hf.sub hh).abs (hg.sub hk).abs).le
  apply integral_mono (hfg.sub hhk).abs ((hf.sub hh).abs.add (hg.sub hk).abs)
  intro x
  change |f x*g x-h x*k x| ≤ |f x-h x|+|g x-k x|
  rw [show f x*g x-h x*k x = (f x-h x)*g x+h x*(g x-k x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (h₁ _))
    (mul_le_of_le_one_left (abs_nonneg _) (h₂ _))

theorem side_gap (G : Samples α Y) {p : X → Y} (hp : Measurable p) {e : ℝ}
    (s : ℤ) (l : EndList α) (t d : ℤ)
    (he : ∀ a t, (∫ x, |F.read a t x - G.read a (t+d) (p x)| ∂μ) ≤ e) :
    (∫ x, |F.side s l t x - G.side s l (t+d) (p x)| ∂μ) ≤ l.length * e := by
  induction l generalizing t with
  | nil => simp [side]
  | cons q l ih =>
    simp only [side,show t+d+s*q.2 = t+s*q.2+d by ring,List.length_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * e) e]
    exact (product_gap (Comparison.integrable_unit μ (F.meas q.1 _) (F.unit _ _))
      (Comparison.integrable_unit μ (F.side_meas s l _) (F.side_unit _ _ _))
      (Comparison.integrable_unit μ ((G.meas q.1 _).comp hp) (fun x => G.unit _ _ (p x)))
      (Comparison.integrable_unit μ ((G.side_meas s l _).comp hp) (fun x => G.side_unit _ _ _ (p x)))
      (F.side_unit _ _ _) (fun x => G.unit _ _ (p x))).trans (add_le_add (he _ _) (ih _))

theorem test_gap (G : Samples α Y) {p : X → Y} (hp : Measurable p) {e : ℝ}
    (l r : EndList α)
    (he : ∀ a t, (∫ x, |F.read a t x - G.read a t (p x)| ∂μ) ≤ e) :
    (∫ x, |F.test l r x - G.test l r (p x)| ∂μ) ≤ (l.length + r.length : ℝ)*e := by
  have h (s : ℤ) (w : EndList α) := F.side_gap G (μ := μ) hp (e := e) s w 0 0 (by simpa)
  rw [add_mul]
  exact (product_gap (Comparison.integrable_unit μ (F.side_meas (-1) l 0) (F.side_unit _ _ _))
    (Comparison.integrable_unit μ (F.side_meas 1 r 0) (F.side_unit _ _ _))
    (Comparison.integrable_unit μ ((G.side_meas (-1) l 0).comp hp) (fun x => G.side_unit _ _ _ (p x)))
    (Comparison.integrable_unit μ ((G.side_meas 1 r 0).comp hp) (fun x => G.side_unit _ _ _ (p x)))
    (F.side_unit _ _ _) (fun x => G.side_unit _ _ _ (p x))).trans (add_le_add (h _ l) (h _ r))

theorem compare (H : Samples α Z) (G : Samples α Y)
    {ν : Measure Z} [IsProbabilityMeasure ν] {p : X → Y} {q : Z → Y}
    (hp : Measurable p) (hq : Measurable q) {e : ℝ} (l r : EndList α)
    (he : ∀ a t, (∫ x, |F.read a t x - G.read a t (p x)| ∂μ) ≤ e)
    (he' : ∀ a t, (∫ z, |H.read a t z - G.read a t (q z)| ∂ν) ≤ e) :
    |F.expect μ l r - H.expect ν l r| ≤
      2 * Comparison.tv (μ.map p) (ν.map q) + 2*(l.length + r.length : ℝ)*e := by
  have h := Comparison.comparison μ ν p q _ _ _ hp hq (F.test_integrable μ l r)
    (H.test_integrable ν l r) (G.test_meas l r) (G.test_unit l r)
  unfold expect
  linarith only [h,F.test_gap G hp l r he,H.test_gap G hq l r he']

end Samples
end KS.RealTime
