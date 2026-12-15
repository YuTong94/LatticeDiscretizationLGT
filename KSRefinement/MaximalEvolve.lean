import KSRefinement.MaximalSlice

/-!
# Pointwise heat estimates and their spatial envelopes

At the differentiated time, the price is a factor four for
addition and exactly two further inverse powers of length.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Wilson
variable {N : ℕ} [NeZero N]
variable {F : Ω → Field N} {l : List (Vertex N)} {u α p s : ℝ} {d : ℕ}

def HeatBounds (μ : Measure Ω) (k : ℕ) (F : Ω → Field N) (α b : ℝ) :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ l : List (Vertex N), Steps l → l.length ≤ 5 → ∀ z,
    Root μ k (fun x => evolve l u (F x) z) (b / length N u^α / length N u^l.length)

theorem HeatBounds.atTime (h : HeatBounds μ k F α b)
    (hu : u ∈ Icc (0:ℝ) 1) (hl : Steps l) (hd : l.length ≤ 1) :
    Slice μ k (length N u) (fun x => evolve l u (F x)) (b / length N u^α / length N u^l.length) := by
  intro j hj hn z
  have hh := h u hu (j++l) (hj.append hl) (by rw [List.length_append]; omega) z
  rw [List.length_append,pow_add,mul_comm (length N u^j.length),← div_div] at hh
  simp only [← word_evolve,ContinuousLinearMap.mul_apply] at hh
  exact hh

theorem HeatBounds.rate (h : HeatBounds μ k F α b) (hk : 0 < k)
    (hu : u ∈ Icc (0:ℝ) 1) (hl : Steps l) (hd : l.length ≤ 3) (z : Vertex N) :
    Root μ k (fun x => SpatialHeat.rate l u (F x) z)
      (4 * (b / length N u^α / length N u^l.length) / length N u^2) := by
  have he (i : Fin 2) := h _ hu (second i l) (hl.second i) (by
    simp only [second,List.length_cons]
    omega) z
  have hh := ((he 0).add (he 1) hk).neg
  rw [show (second 0 l).length = l.length + 2 from rfl,pow_add,← div_div,
    ← mul_div_assoc] at hh
  simp only [rate_eq,ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
    Pi.neg_apply,Pi.add_apply]
  exact hh

theorem HeatBounds.atRate (h : HeatBounds μ k F α b) (hk : 0 < k)
    (hu : u ∈ Icc (0:ℝ) 1) (hl : Steps l) (hd : l.length ≤ 1) :
    Slice μ k (length N u) (fun x => SpatialHeat.rate l u (F x))
      (4 * (b / length N u^α / length N u^l.length) / length N u^2) := by
  intro j hj hn z
  have hh := h.rate hk hu (hj.append hl) (by rw [List.length_append]; omega) z
  rw [List.length_append,pow_add,mul_comm (length N u^j.length),← div_div,← mul_div_assoc,
    div_right_comm _ (length N u^j.length)] at hh
  simp only [← word_rate,ContinuousLinearMap.mul_apply] at hh
  exact hh

end KS.Maximal
