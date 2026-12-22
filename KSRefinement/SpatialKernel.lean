import KSRefinement.SpatialMatrix

/-!
# Heat matrices meet the spatial averaging estimates

The constants are independent of mesh and depend on the length of
the list of signed unit differences. Times range from zero to one.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

open Reconstruction.Averaging

def kernelCost (m : ℕ) := 4 * cost m + 2 * cost (m+1) + (2 * cost (m+1) + cost (m+2))

theorem cost_le_kernel (m : ℕ) : cost m ≤ kernelCost m := by
  unfold kernelCost
  linarith [cost_pos m,cost_pos (m+1),cost_pos (m+2)]

theorem kernelCost_pos (m : ℕ) : 0 < kernelCost m := (cost_pos _).trans_le (cost_le_kernel _)

theorem word_one {l : List (Vertex N)} (hl : Steps l) (hu : 0 ≤ u) (i : Fin 2) :
    length N u ^ (l.length+1) *
      ‖diff (axis i) * (word l * heat N u)‖ ≤ cost (l.length+1) := by
  rw [← mul_assoc]
  simpa only [List.length_cons,word] using word_heat (hl.cons (step_axis i)) hu

theorem word_two {l : List (Vertex N)} (hl : Steps l) (hu : 0 ≤ u) :
    length N u ^ (l.length+2) *
      ‖diff (axis 1) * (diff (axis 0) * (word l * heat N u))‖ ≤ cost (l.length+2) := by
  rw [← mul_assoc (diff (axis 0))]
  simpa only [List.length_cons,word] using word_one (hl.cons (step_axis 0)) hu 1

private theorem scale_est {m : ℕ} {a b c d e U : ℝ} (hU : 0 < U) (hU' : U ≤ 2)
    (h : e ≤ a+b+(c+d)) (ha : U^m * a ≤ cost m) (hb : U^(m+1) * b ≤ cost (m+1))
    (hc : U^(m+1) * c ≤ cost (m+1)) (hd : U^(m+2) * d ≤ cost (m+2)) :
    U^m * U^2 * e ≤ kernelCost m := by
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ U^m * U^2 by positivity)
  have ha' := (mul_le_mul_of_nonneg_left ha (sq_nonneg U)).trans
    (mul_le_mul_of_nonneg_right (show U^2 ≤ 4 by nlinarith) (cost_pos _).le)
  have hb' := (mul_le_mul_of_nonneg_left hb hU.le).trans
    (mul_le_mul_of_nonneg_right hU' (cost_pos _).le)
  have hc' := (mul_le_mul_of_nonneg_left hc hU.le).trans
    (mul_le_mul_of_nonneg_right hU' (cost_pos _).le)
  unfold kernelCost
  refine he.trans (le_trans ?_ (add_le_add (add_le_add ha' hb') (add_le_add hc' hd)))
  apply le_of_eq
  ring

private theorem entry_est {m : ℕ} {U a : ℝ} (hU : 0 < U)
    (h : U^m * U^2 * (N^2 * a) ≤ kernelCost m) :
    a ≤ kernelCost m / U^m * (mesh N / U)^2 := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold mesh
  field_simp
  exact le_trans (by apply le_of_eq; ring) h

theorem heat_kernel {l : List (Vertex N)} (hl : Steps l) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Kernel (matrix (word l * heat N u)) (mesh N) (length N u)
      (kernelCost l.length / length N u ^ l.length) := by
  have hU := length_pos N hu
  have hinv := (word_inv l).mul (heat_inv N u)
  have hn : ‖word l * heat N u‖ ≤ kernelCost l.length / length N u ^ l.length := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (word_heat hl hu).trans (cost_le_kernel _)
  refine ⟨mesh_pos N,hU,(norm_nonneg _).trans hn,
    fun x => (matrix_rows _ x).trans hn,fun y => (hinv.matrix_cols y).trans hn,?_⟩
  intro x y
  exact entry_est hU (scale_est hU (length_le_two N hu hu') (hinv.entry x y)
    (word_heat hl hu) (word_one hl hu 0) (word_one hl hu 1) (word_two hl hu))

end KS.SpatialHeat
