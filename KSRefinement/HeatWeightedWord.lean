import KSRefinement.HeatWeightedRows
import KSRefinement.SpatialTime

/-!
# Exponential rows of arbitrary spatial differences of heat
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U V C D : ℝ}
  {F G : Op N}


def wordCost : ℕ → ℝ
  | 0 => weightedCost
  | m+1 => 2^(m+1) * (weightedCost * wordCost m)

theorem wordCost_pos (m : ℕ) : 0 < wordCost m := by
  have h := weightedCost_pos
  induction m with
  | zero => exact h
  | succ m ih => rw [wordCost]; positivity

theorem length_at_half (N : ℕ) [NeZero N] (hu : 0 ≤ u) :
    length N (u/2) ≤ length N u :=
  Real.sqrt_le_sqrt (add_le_add_right (half_le_self hu) _)

theorem evolve_split (a : Vertex N) (l : List (Vertex N)) (u : ℝ) :
    evolve (a::l) u = evolve [a] (u/2) * evolve l (u/2) := by
  simp only [evolve,word,mul_one]
  conv_lhs => rhs; rw [← add_halves u,heat_add]
  rw [mul_assoc (diff a),mul_assoc (diff a),← mul_assoc (word l),
    ((heat_inv N (u/2)).word_comm l).eq,mul_assoc (heat N (u/2))]
  exact congrArg (fun x => diff a * (heat N (u/2) * x))
    ((heat_inv N (u/2)).word_comm l).eq

theorem weighted_word {l : List (Vertex N)} (hl : Steps l) (hu : 0 ≤ u) :
    WeightedRows (evolve l u) (length N u) (wordCost l.length / length N u ^ l.length) := by
  induction l generalizing u with
  | nil => exact exponential_row hl (by simp) hu
  | cons a l ih =>
    have ha : Steps [a] := Steps.nil.cons (hl a (by simp))
    have hl' : Steps l := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have ht : 0 ≤ u/2 := by positivity
    have hU := length_pos N hu
    have hV := length_pos N ht
    have hC := wordCost_pos l.length
    have hw := weightedCost_pos
    have he : WeightedRows (evolve [a] (u/2)) (length N (u/2)) (weightedCost / length N (u/2)) := by
      simpa only [WeightedRows,evolve,List.length_cons,List.length_nil,Nat.zero_add,pow_one] using
        exponential_row ha (by simp) ht
    have hd := (he.mul (ih hl' ht) hV (by positivity)).mono hV (length_at_half N hu)
    rw [evolve_split]
    intro x
    refine (hd x).trans ?_
    rw [List.length_cons,wordCost,div_mul_div_comm,← pow_succ']
    refine (le_div_iff₀ (by positivity)).mpr ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU.le (length_half N hu) _)
      (by positivity)).trans_eq ?_
    rw [mul_pow]
    field_simp
    ring

end KS.SpatialHeat
