import KSRefinement.SpatialSemigroup

/-!
# Iterated differences of the heat operator

For each derivative split the elapsed time in half. This gives
constants depending only on the number of differences.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}


def invariant (F : Op N) : Prop := ∀ a, Commute (move a) F

theorem invariant.one (N : ℕ) [NeZero N] : invariant (1 : Op N) := fun _ => Commute.one_right _

theorem invariant.mul {F G : Op N} (hF : invariant F) (hG : invariant G) :
    invariant (F * G) := fun a => (hF a).mul_right (hG a)

theorem invariant.diff_comm {F : Op N} (hF : invariant F) (a : Vertex N) :
    Commute (diff a) F := ((hF a).sub_left (Commute.one_left _)).smul_left _

theorem diff_inv (a : Vertex N) : invariant (diff a) :=
  fun b => ((inc_move a b).smul_left _).symm

theorem heat_inv (N : ℕ) [NeZero N] (u : ℝ) : invariant (heat N u) :=
  fun b => move_heat b u

def word : List (Vertex N) → Op N
  | [] => 1
  | a :: l => diff a * word l

def Steps (l : List (Vertex N)) := ∀ a ∈ l, step a

omit [NeZero N] in
theorem Steps.nil : Steps ([] : List (Vertex N)) := by simp [Steps]

omit [NeZero N] in
theorem Steps.cons {l : List (Vertex N)} (hl : Steps l) {a : Vertex N} (ha : step a) :
    Steps (a :: l) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hh
  · exact ha
  exact hl _ hh

theorem word_inv (l : List (Vertex N)) : invariant (word l) := by
  induction l with
  | nil => exact invariant.one N
  | cons a l ih => exact (diff_inv a).mul ih

theorem invariant.word_comm {F : Op N} (hF : invariant F) (l : List (Vertex N)) :
    Commute (word l) F := by
  induction l with
  | nil => exact Commute.one_left F
  | cons a l ih => exact (hF.diff_comm a).mul_left ih

def cost : ℕ → ℝ
  | 0 => 1
  | m+1 => 2^(m+1) * (3 * cost m)

theorem cost_pos (m : ℕ) : 0 < cost m := by
  induction m with
  | zero => exact one_pos
  | succ m ih => rw [cost]; positivity

theorem word_heat {l : List (Vertex N)} (hl : Steps l) (hu : 0 ≤ u) :
    length N u ^ l.length * ‖word l * heat N u‖ ≤ cost l.length := by
  induction l generalizing u with
  | nil =>
    rw [word,one_mul,List.length_nil,pow_zero,one_mul,cost]
    exact heat_contract N hu
  | cons a l ih =>
    have ha : step a := hl a (by simp)
    have hl' : Steps l := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have ht : 0 ≤ u/2 := by positivity
    have he : word (a::l) * heat N u =
        diff a * heat N (u/2) * (word l * heat N (u/2)) := by
      conv_lhs => rhs; rw [← add_halves u,heat_add]
      rw [word,mul_assoc (diff a),mul_assoc (diff a),← mul_assoc (word l),
        ((heat_inv N (u/2)).word_comm l).eq,mul_assoc (heat N (u/2))]
      exact congrArg (fun x => diff a * (heat N (u/2) * x))
        ((heat_inv N (u/2)).word_comm l).eq
    rw [he,List.length_cons,cost]
    refine (mul_le_mul (pow_le_pow_left₀ (length_pos N hu).le (length_half N hu) _)
      (norm_mul_le _ _) (norm_nonneg _) (by have := length_pos N ht; positivity)).trans ?_
    rw [mul_pow]
    apply le_trans (b := (2:ℝ)^(l.length+1) * ((length N (u/2) *
      ‖diff a * heat N (u/2)‖) * (length N (u/2)^l.length * ‖word l * heat N (u/2)‖)))
    · apply le_of_eq; ring
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha.gradient_est ht) (ih hl' ht)
      (by have := length_pos N ht; positivity) (by norm_num)) (by positivity)

end KS.SpatialHeat
