import KSRefinement.StrideEvolution

/-!
# Aligned point restriction and the exact Laplacian difference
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

def aligned (N m : ℕ) (z : Vertex M) : Vertex N :=
  (m * (z.1.val : ZMod N), m * (z.2.val : ZMod N))

omit [NeZero N] in
theorem aligned_coord (hn : N = M*m) (j : ℤ) :
    (m:ZMod N) * ((j : ZMod M).val : ZMod N) = ((m:ℤ)*j : ℤ) := by
  have he : (M:ℤ) ∣ (((j:ZMod M).val:ℤ) - j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
      ZMod.natCast_zmod_val,sub_self]
  have hd : (N:ℤ) ∣ (m:ℤ) * (((j:ZMod M).val:ℤ) - j) := by
    rw [hn,Nat.cast_mul,mul_comm (M:ℤ)]
    exact mul_dvd_mul_left _ he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,mul_sub,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,sub_eq_zero] at hd
  exact hd

omit [NeZero N] in
theorem aligned_int (hn : N = M*m) (x y : ℤ) :
    aligned N m ((x:ZMod M),(y:ZMod M)) = ((((m:ℤ)*x:ℤ):ZMod N),(((m:ℤ)*y:ℤ):ZMod N)) :=
  Prod.ext (aligned_coord hn x) (aligned_coord hn y)

omit [NeZero N] in
theorem aligned_add (hn : N = M*m) (z w : Vertex M) :
    aligned N m (z+w) = aligned N m z + aligned N m w := by
  have rep (a : Vertex M) : ∃ x y : ℤ, a = ((x:ZMod M),(y:ZMod M)) :=
    ⟨a.1.val,a.2.val,by simp⟩
  obtain ⟨x,y,rfl⟩ := rep z
  obtain ⟨u,v,rfl⟩ := rep w
  rw [Prod.mk_add_mk,← Int.cast_add,← Int.cast_add,aligned_int hn,
    aligned_int hn,aligned_int hn]
  simp [mul_add]

omit [NeZero N] in
theorem aligned_axis (hn : N = M*m) (i : Fin 2) :
    aligned N m (axis (n := M) i) = m • axis i := by
  fin_cases i
  · simpa [axis,nsmul_eq_mul] using aligned_int hn 1 0
  simpa [axis,nsmul_eq_mul] using aligned_int hn 0 1

def restrict (M N m : ℕ) [NeZero M] [NeZero N] :
    SpatialHeat.Field N →L[ℝ] SpatialHeat.Field M :=
  ContinuousLinearMap.pi fun z => ContinuousLinearMap.proj (aligned N m z)

theorem restrict_apply (m : ℕ) (f : SpatialHeat.Field N) (z : Vertex M) :
    restrict M N m f z = f (aligned N m z) := rfl

theorem restrict_le (M m : ℕ) [NeZero M] (f : SpatialHeat.Field N) :
    ‖restrict M N m f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun z => norm_le_pi_norm f (aligned N m z))

omit [NeZero N] in
theorem aligned_neg (hn : N = M*m) (a : Vertex M) :
    aligned N m (-a) = -aligned N m a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← aligned_add hn,neg_add_cancel]
  simp [aligned]

theorem restrict_increment (hn : N = M*m) (a : Vertex M) (f : SpatialHeat.Field N) :
    increment a (restrict M N m f) = restrict M N m (increment (aligned N m a) f) := by
  ext x
  change f (aligned N m (x+a)) - f (aligned N m x) = f (aligned N m x + _) - f (aligned N m x)
  rw [aligned_add hn]

theorem restrict_line (hn : N = M*m) (i : Fin 2) (f : SpatialHeat.Field N) :
    line (axis i) (restrict M N m f) = restrict M N m (line (m • axis i) f) := by
  rw [line,line,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    restrict_increment hn,restrict_increment hn,aligned_neg hn,aligned_axis hn,map_add]

theorem restrict_laplace (hn : N = M*m) (f : SpatialHeat.Field N) :
    laplace M (restrict M N m f) - restrict M N m (laplace N f) =
      restrict M N m (discrepancy M m f) := by
  simp only [laplace,generator,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    restrict_line hn,discrepancy,defect,smul_add,map_add,map_sub,map_smul]
  abel

end KS.SpatialHeat
