import KSRefinement.ZoneAverage
import KSRefinement.CircleUniqueness

/-!
# Interchange with the normalized zone average

The majorant here does not depend on momentum. The result applies
both to finite sums over directions and to absolutely summable rows.
-/

noncomputable section
namespace KS.Brillouin
open MeasureTheory Fiber Strip Real Finset

variable {ι : Type} [Countable ι] {b : ι → ℝ}

theorem mean_hasSum {f : ι → ℝ → ℂ} {g : ℝ → ℂ} (hb : Summable b)
    (hf : ∀ i, Continuous (f i)) (hn : ∀ i x, ‖f i x‖ ≤ b i)
    (hs : ∀ x, HasSum (fun i => f i x) (g x)) :
    HasSum (fun i => mean (f i)) (mean g) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := -π) (b := π) (F := f) (f := g) (fun i _ => b i)
    (fun i => (hf i).aestronglyMeasurable)
    (fun i => Filter.Eventually.of_forall fun x _ => hn i x)
    (Filter.Eventually.of_forall fun _ _ => hb)
    intervalIntegrable_const (Filter.Eventually.of_forall fun x _ => hs x)
  exact h.mul_left _

theorem avg_hasSum {f : ι → Momentum → ℂ} {g : Momentum → ℂ} (hb : Summable b)
    (hf : ∀ i, Continuous (f i)) (hn : ∀ i x, ‖f i x‖ ≤ b i)
    (hs : ∀ x, HasSum (fun i => f i x) (g x)) :
    HasSum (fun i => avg (f i)) (avg g) := by
  unfold avg
  refine mean_hasSum hb (fun i => mean_outer_continuous (hf i))
    (fun i _ => mean_norm fun _ => mean_norm fun _ => hn i _) ?_
  intro a
  refine mean_hasSum hb (fun i => mean_inner_continuous (hf i) a)
    (fun i _ => mean_norm fun _ => hn i _) ?_
  intro t
  exact mean_hasSum hb (fun i => by fun_prop) (fun i _ => hn i _) (fun _ => hs _)

theorem avg_sum {κ : Type} {s : Finset κ} {f : κ → Momentum → ℂ} (hf : ∀ i, Continuous (f i)) :
    avg (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg,mean]
  | @insert i s hi ih =>
    have hg : Continuous (fun θ => ∑ j ∈ s, f j θ) := continuous_finset_sum _ fun j _ => hf j
    simp only [sum_insert hi,← ih]
    have ha := avg_sub (hf i) hg.neg
    simp only [Pi.neg_apply,sub_neg_eq_add] at ha
    have hn : avg (fun θ => -∑ j ∈ s, f j θ) = -avg (fun θ => ∑ j ∈ s, f j θ) := by
      simp only [avg,mean,Pi.neg_apply,intervalIntegral.integral_neg,mul_neg]
    rw [hn,sub_neg_eq_add] at ha
    exact ha

theorem char_continuous (n : Cover.Site) :
    Continuous (fun θ => character (center θ) n) := (character_regular zero_lt_one n).continuous

theorem char_point (n : Cover.Site) (a b d : ℝ) :
    character (center (point a b d)) n = tone (n 0) a * tone (n 1) b * tone (n 2) d := by
  rw [character,Fin.prod_univ_three]
  rfl

theorem avg_char (n : Cover.Site) :
    avg (fun θ => character (center θ) n) = if n = 0 then 1 else 0 := by
  simp only [avg,char_point,mean_const_mul,mean_mul_const,mean_tone]
  have he : n = 0 ↔ n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0 := by
    constructor
    · rintro rfl; simp
    rintro ⟨h₀,h₁,h₂⟩
    funext i; fin_cases i
    · exact h₀
    · exact h₁
    exact h₂
  simp only [he]
  by_cases h₀ : n 0 = 0 <;> by_cases h₁ : n 1 = 0 <;> by_cases h₂ : n 2 = 0 <;>
    simp [h₀,h₁,h₂]

end KS.Brillouin
