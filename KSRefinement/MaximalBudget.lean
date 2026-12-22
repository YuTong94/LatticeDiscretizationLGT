import KSRefinement.JointMomentTail

/-!
# Expectation bounds for nonnegative envelopes

These estimates apply to any underlying probability space. Keeping
the power inside the integrand avoids repeated extraction of roots
when passing from points to whole spatial grids and time intervals.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}

structure MeanBound (μ : Measure Ω) (f : Ω → ℝ) (b : ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  int : Integrable f μ
  bound : (∫ x, f x ∂μ) ≤ b

theorem MeanBound.nonneg (h : MeanBound μ f b) : 0 ≤ b :=
  (integral_nonneg h.nn).trans h.bound

theorem MeanBound.mono (h : MeanBound μ f b) (hb : b ≤ c) : MeanBound μ f c :=
  ⟨h.nn,h.int,h.bound.trans hb⟩

theorem MeanBound.add (hf : MeanBound μ f a) (hg : MeanBound μ g b) :
    MeanBound μ (fun x => f x + g x) (a+b) := by
  refine ⟨fun x => add_nonneg (hf.nn x) (hg.nn x),hf.int.add hg.int,?_⟩
  rw [integral_add hf.int hg.int]
  exact add_le_add hf.bound hg.bound

theorem MeanBound.scale (h : MeanBound μ f b) (ha : 0 ≤ a) :
    MeanBound μ (fun x => a * f x) (a*b) := by
  refine ⟨fun x => mul_nonneg ha (h.nn x),h.int.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound ha

theorem MeanBound.divide (h : MeanBound μ f b) (ha : 0 ≤ a) :
    MeanBound μ (fun x => f x / a) (b/a) := by
  simpa only [div_eq_inv_mul] using h.scale (inv_nonneg.mpr ha)

theorem MeanBound.major (h : MeanBound μ f b) (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hle : ∀ x, g x ≤ f x) : MeanBound μ g b := by
  have hi := h.int.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun x => by rw [Real.norm_of_nonneg (hn x)]; exact hle x))
  exact ⟨hn,hi,(integral_mono hi h.int hle).trans h.bound⟩

theorem MeanBound.sum {F : I → Ω → ℝ} {B : I → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, MeanBound μ (F i) (B i)) :
    MeanBound μ (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, B i) := by
  have hi := fun i hi => (h i hi).int
  refine ⟨fun x => sum_nonneg (fun i hi => (h i hi).nn x),integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_le_sum fun i hi => (h i hi).bound

theorem MeanBound.mean [Fintype I] [Nonempty I] {F : I → Ω → ℝ}
    (h : ∀ i, MeanBound μ (F i) b) :
    MeanBound μ (fun x => (∑ i, F i x) / Fintype.card I) b := by
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have hh := (MeanBound.sum (F := F) (B := fun _ => b) univ (fun i _ => h i)).divide hn.le
  rwa [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hn.ne'] at hh

theorem pow_nn (a : ℝ) (m : ℕ) : 0 ≤ a^(2*m) := by rw [pow_mul]; positivity

theorem pow_abs (a : ℝ) (m : ℕ) : |a|^(2*m) = a^(2*m) := by rw [pow_mul,sq_abs,pow_mul]

theorem MeanBound.abs_pow (h : MeanBound μ (fun x => f x ^ (2*m)) b) :
    MeanBound μ (fun x => |f x| ^ (2*m)) b := by simpa only [pow_abs]

theorem MeanBound.scale_pow (h : MeanBound μ (fun x => f x ^ k) b) (ha : 0 ≤ a) :
    MeanBound μ (fun x => (a * f x) ^ k) (a^k*b) := by
  simp only [mul_pow]
  exact h.scale (by positivity)

theorem MeanBound.of_scale (h : MeanBound μ (fun x => a * f x) b) (ha : 0 < a) :
    MeanBound μ f (b/a) := by
  simpa only [mul_div_cancel_left₀ _ ha.ne'] using h.divide ha.le

end KS.Maximal

namespace KS.Tile.Route
open KS.Maximal
variable {N T n k m : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {f : R.Inputs → ℝ} {C : ℝ}

theorem Moment.budget (h : R.Moment f m C) :
    MeanBound R.joint (fun x => f x ^ (2*m)) (C^(2*m)) :=
  ⟨fun _ => pow_nn _ _,h.2.1,h.2.2⟩

theorem Moment.of_budget (hc : 0 ≤ C)
    (h : MeanBound R.joint (fun x => f x ^ (2*m)) (C^(2*m))) : R.Moment f m C :=
  ⟨hc,h.int,h.bound⟩

end KS.Tile.Route
