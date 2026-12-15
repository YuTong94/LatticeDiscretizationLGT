import KSRefinement.StrideDefect

/-!
# Consistency of a heat evolution started from a Lipschitz field

The first bound loses a single inverse length. The second
loses three inverse lengths and gains two coarse mesh factors.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

open Finset
variable {m : ℕ} {a : Vertex N}
variable {M : ℕ} [NeZero M] {L : ℝ} {f : SpatialHeat.Field N}

def Gradient (f : SpatialHeat.Field N) (L : ℝ) : Prop :=
  ∀ a, step a → ‖diff a f‖ ≤ L

theorem Gradient.nonneg (h : Gradient f L) : 0 ≤ L :=
  (norm_nonneg _).trans (h _ (step_axis 0))

theorem Gradient.word (h : Gradient f L) {l : List (Vertex N)}
    (hl : Steps l) (ha : step a) (hu : 0 ≤ u) :
    length N u ^ l.length * ‖SpatialHeat.word l (diff a (heat N u f))‖ ≤ cost l.length * L := by
  have he : diff a (heat N u f) = heat N u (diff a f) :=
    congrArg (fun F : Op N => F f) ((heat_inv N u).diff_comm a).eq
  rw [he]
  have hp := length_pos N hu
  refine (mul_le_mul_of_nonneg_left
    ((SpatialHeat.word l * heat N u : Op N).le_opNorm (diff a f)) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (word_heat hl hu) (h _ ha) (norm_nonneg _) (cost_pos _).le

omit [NeZero M] in
theorem Gradient.one_bound (h : Gradient f L) (hn : N = M*m) (i : Fin 2) (hu : 0 ≤ u) :
    length N u * ‖defect M m (axis i) (heat N u f)‖ ≤ 2 * (cost 1 * L) := by
  have he := h.word (Steps.nil.cons (step_axis i)) (step_neg i) hu
  rw [show [axis (n := N) i].length = 1 from rfl,pow_one,SpatialHeat.word,
    SpatialHeat.word,mul_one] at he
  refine (mul_le_mul_of_nonneg_left (defect_low hn _ _) (length_pos N hu).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he zero_le_two

theorem Gradient.three_bound (h : Gradient f L) (hn : N = M*m) (i : Fin 2) (hu : 0 ≤ u) :
    length N u^3 * ‖defect M m (axis i) (heat N u f)‖ ≤
      2*mesh M^2 * (cost 3 * L) := by
  have he := h.word (((Steps.nil.cons (step_axis i)).cons (step_neg i)).cons
    (step_axis i)) (step_neg i) hu
  simp only [SpatialHeat.word,mul_one,ContinuousLinearMap.mul_apply] at he
  refine (mul_le_mul_of_nonneg_left (defect_high hn _ _)
    (pow_nonneg (length_pos N hu).le _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

def discrepancy (M m : ℕ) (f : SpatialHeat.Field N) :=
  defect M m (axis 0) f + defect M m (axis 1) f

def consistencyCost := 4*(cost 1 + cost 3)

theorem consistencyCost_pos : 0 < consistencyCost :=
  mul_pos (by norm_num) (add_pos (cost_pos _) (cost_pos _))

omit [NeZero M] in
theorem Gradient.low (h : Gradient f L) (hn : N = M*m) (hu : 0 ≤ u) :
    length N u * ‖discrepancy M m (heat N u f)‖ ≤ consistencyCost * L := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (length_pos N hu).le).trans ?_
  rw [mul_add,consistencyCost]
  linarith only [h.one_bound hn 0 hu,h.one_bound hn 1 hu,mul_nonneg (cost_pos 3).le h.nonneg]

theorem Gradient.high (h : Gradient f L) (hn : N = M*m) (hu : 0 ≤ u) :
    length N u^3 * ‖discrepancy M m (heat N u f)‖ ≤ consistencyCost * L * mesh M^2 := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..)
    (pow_nonneg (length_pos N hu).le _)).trans ?_
  rw [mul_add,consistencyCost]
  linarith only [h.three_bound hn 0 hu,h.three_bound hn 1 hu,
    mul_nonneg (mul_nonneg (cost_pos 1).le h.nonneg) (sq_nonneg (mesh M))]

end KS.SpatialHeat
