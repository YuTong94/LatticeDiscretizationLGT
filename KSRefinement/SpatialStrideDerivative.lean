import KSRefinement.SpatialForcingBounds

/-!
# A coarse difference as a stride on the fine grid

Averaging over the stride costs no factor depending on the ratio.
An additional first difference controls the error from replacing
that average by its initial value.
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Wilson Finset
variable {f g : Data N} {a : Vertex N} {L C : ℝ}
open Set MeasureTheory
variable {Y Z q w : ℝ → Data N} {s : Set ℝ} {d r : ℝ}
open Real
variable {K τ : ℝ}
variable {b : Vertex M}

def longD (M m : ℕ) (a : Vertex N) := each ((M:ℝ) • increment (m • a))

omit [NeZero N] in
theorem paired_step (hn : N = M*m) (hb : step b) :
    ∃ a : Vertex N, step a ∧ aligned N m b = m • a := by
  obtain ⟨i,rfl|rfl⟩ := hb
  · exact ⟨_,step_axis i,aligned_axis hn i⟩
  exact ⟨_,step_neg i,by rw [aligned_neg hn,aligned_axis hn,smul_neg]⟩

theorem D_sample (hn : N = M*m) (he : aligned N m b = m • a) (f : Data N) :
    D b (sample M N m f) = sample M N m (longD M m a f) := by
  funext i
  change ((M:ℝ) • increment b) (SpatialHeat.restrict M N m (f i)) =
    SpatialHeat.restrict M N m (((M:ℝ) • increment (m • a)) (f i))
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    restrict_increment hn,he,map_smul]

omit [NeZero M] in
theorem mesh_ratio (hn : N = M*m) : (m:ℝ)*mesh N = mesh M := by
  have hm : m ≠ 0 := by
    intro he
    apply NeZero.ne N
    rw [hn,he,mul_zero]
  rw [mesh,hn,Nat.cast_mul,mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm),one_mul,mesh]

omit [NeZero M] in
theorem mesh_order (hn : N = M*m) : mesh N ≤ mesh M := by
  have hm : 1 ≤ m := by
    have hp := NeZero.pos N
    rw [hn] at hp
    exact Nat.pos_of_mul_pos_left hp
  rw [← mesh_ratio hn]
  exact le_mul_of_one_le_left (mesh_pos N).le (by exact_mod_cast hm)

omit [NeZero M] in
theorem longD_eq (hn : N = M*m) (a : Vertex N) (f : Data N) :
    (m:ℝ) • longD M m a f = ∑ i ∈ range m, shift (i • a) (D a f) := by
  funext o
  rw [Pi.smul_apply,sum_apply]
  change (m:ℝ) • (((M:ℝ) • increment (m • a)) (f o)) =
    ∑ i ∈ range m, move (i • a) (diff a (f o))
  rw [ContinuousLinearMap.smul_apply,smul_smul,mul_comm,← Nat.cast_mul,← hn,
    ← ContinuousLinearMap.smul_apply,← diff,← stride_diff,ContinuousLinearMap.mul_apply,
    stride,ContinuousLinearMap.sum_apply]

omit [NeZero M] in
theorem longD_norm (hn : N = M*m) (a : Vertex N) (f : Data N) :
    ‖longD M m a f‖ ≤ ‖D a f‖ := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
    (show 0 < M*m by rw [← hn]; exact NeZero.pos N))
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.norm_of_nonneg hp.le,← norm_smul,longD_eq hn,Real.norm_of_nonneg hp.le]
  exact (norm_sum_le ..).trans ((sum_le_sum (fun i _ => shift_norm (i • a) (D a f))).trans_eq
    (by simp))

theorem Slope.sample_bound (h : Slope f A) (hn : N = M*m) :
    Slope (sample M N m f) A := by
  intro b hb
  obtain ⟨a,ha,he⟩ := paired_step hn hb
  rw [D_sample hn he]
  exact (SpatialFlow.sample_bound ..).trans ((longD_norm hn _ _).trans (h _ ha))

theorem longD_comm (M m : ℕ) (a c : Vertex N) (f : Data N) :
    D c (longD M m a f) = longD M m a (D c f) := by
  funext i
  have h : invariant ((M:ℝ) • increment (m • a)) :=
    fun b => ((inc_move (m • a) b).symm.smul_right _)
  exact congrArg (fun L : Op N => L (f i)) (h.diff_comm c).eq

theorem longD_heat (M m : ℕ) (a : Vertex N) (f : Data N) (t : ℝ) :
    longD M m a (P N t f) = P N t (longD M m a f) := by
  funext i
  have h := (((move_heat (m • a) t).sub_left (Commute.one_left _)).smul_left (M:ℝ))
  exact congrArg (fun L : Op N => L (f i)) h.eq

theorem Slope.many (h : Slope f A) (ha : step a) (i : ℕ) :
    ‖shift (i • a) f - f‖ ≤ i * (mesh N * A) := by
  refine data_le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mesh_pos N).le h.nonneg)) fun o x => ?_
  rw [Pi.sub_apply,Pi.sub_apply,shift_apply]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm ((i:ℝ)*_)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f o (x+i • a)) _).trans
      (add_le_add (h.change ha o _) ih)

omit [NeZero M] in
theorem longD_error (hn : N = M*m) (ha : step a) (h : Slope (D a f) A) :
    ‖longD M m a f - D a f‖ ≤ mesh M * A := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
    (show 0 < M*m by rw [← hn]; exact NeZero.pos N))
  have he : (m:ℝ) • D a f = ∑ _ ∈ range m, D a f := by
    rw [sum_const,card_range,Nat.cast_smul_eq_nsmul]
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.norm_of_nonneg hp.le,← norm_smul,smul_sub,longD_eq hn,he,
    ← sum_sub_distrib,Real.norm_of_nonneg hp.le]
  have hb (i : ℕ) (hi : i ∈ range m) :
      ‖shift (i • a) (D a f) - D a f‖ ≤ mesh M * A := by
    rw [← mesh_ratio hn,mul_assoc]
    exact (h.many ha i).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp hi).le) (mul_nonneg (mesh_pos N).le h.nonneg))
  exact (norm_sum_le ..).trans ((sum_le_sum hb).trans_eq (by simp))

end KS.SpatialFlow
