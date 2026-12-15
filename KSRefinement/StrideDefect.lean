import KSRefinement.StrideAverage

/-!
# Two consistency bounds for one spatial direction

Measure the difference of the coarse and fine second differences
on the fine grid. The coarse grid has M sites per direction and
the integer stride is m. The fine grid has N = M m sites.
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

def defect (M m : ℕ) (a : Vertex N) (f : SpatialHeat.Field N) :=
  (M:ℝ)^2 • line (m • a) f - (N:ℝ)^2 • line a f

omit [NeZero M] in
theorem defect_eq (hn : N = M*m) (a : Vertex N) (f : SpatialHeat.Field N) :
    defect M m a f = (M:ℝ)^2 • (triangle m a (line a f) - (m:ℝ)^2 • line a f) := by
  have he : (N:ℝ)^2 = (M:ℝ)^2*m^2 := by
    rw [hn,Nat.cast_mul,mul_pow]
  rw [defect,he,stride_line,smul_sub,smul_smul]
  rfl

theorem two_diff (a : Vertex N) (f : SpatialHeat.Field N) :
    diff a (diff (-a) f) = -((N:ℝ)^2 • line a f) := by
  rw [line_eq,ContinuousLinearMap.neg_apply,smul_neg,neg_neg]
  change (diff a * diff (-a) : Op N) f = _
  simp only [diff,smul_mul_assoc,mul_smul_comm,smul_smul,sq,
    ContinuousLinearMap.smul_apply]

theorem two_norm (a : Vertex N) (f : SpatialHeat.Field N) :
    ‖diff a (diff (-a) f)‖ = (N:ℝ)^2*‖line a f‖ := by
  rw [two_diff,norm_neg,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]

theorem four_norm (a : Vertex N) (f : SpatialHeat.Field N) :
    ‖diff a (diff (-a) (diff a (diff (-a) f)))‖ = (N:ℝ)^4 * ‖line a (line a f)‖ := by
  rw [two_norm,two_diff,map_neg,map_smul,norm_neg,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  ring

omit [NeZero M] in
theorem defect_low (hn : N = M*m) (a : Vertex N) (f : SpatialHeat.Field N) :
    ‖defect M m a f‖ ≤ 2*‖diff a (diff (-a) f)‖ := by
  rw [defect_eq hn,norm_smul,Real.norm_of_nonneg (sq_nonneg _),two_norm]
  refine (mul_le_mul_of_nonneg_left (triangle_crude ..) (sq_nonneg _)).trans ?_
  have he : (N:ℝ) = M*(m:ℝ) := by rw [hn,Nat.cast_mul]
  rw [he]
  apply le_of_eq
  ring

theorem defect_high (hn : N = M*m) (a : Vertex N) (f : SpatialHeat.Field N) :
    ‖defect M m a f‖ ≤ 2 * mesh M^2 * ‖diff a (diff (-a) (diff a (diff (-a) f)))‖ := by
  rw [defect_eq hn,norm_smul,Real.norm_of_nonneg (sq_nonneg _),four_norm]
  refine (mul_le_mul_of_nonneg_left (triangle_error ..) (sq_nonneg _)).trans ?_
  have he : (N:ℝ) = M*(m:ℝ) := by rw [hn,Nat.cast_mul]
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [he,mesh]
  apply le_of_eq
  field_simp
  ring

end KS.SpatialHeat
