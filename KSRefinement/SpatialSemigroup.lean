import KSRefinement.SpatialShift

/-!
# Contraction and the spatial gradient of the lattice heat semigroup

The generator is scaled by the square of the site count. The
effective smoothing length keeps the lattice spacing at time zero.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

def mesh (N : ℕ) := (N:ℝ)⁻¹
def length (N : ℕ) (u : ℝ) := Real.sqrt (u + mesh N ^ 2)
def diff (a : Vertex N) := (N:ℝ) • increment a
def step (a : Vertex N) := ∃ i, a = axis i ∨ a = -axis i

theorem mesh_pos (N : ℕ) [NeZero N] : 0 < mesh N := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))

theorem mesh_le (N : ℕ) [NeZero N] : mesh N ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos N)

theorem length_pos (N : ℕ) [NeZero N] (hu : 0 ≤ u) : 0 < length N u := by
  have := mesh_pos N
  unfold length
  positivity

theorem heat_zero (N : ℕ) [NeZero N] : heat N 0 = 1 := by rw [heat,zero_smul,exp_zero]

theorem heat_add (N : ℕ) [NeZero N] (u v : ℝ) :
    heat N (u+v) = heat N u * heat N v := by
  unfold heat
  rw [add_smul]
  let _ : NormedAlgebra ℚ (Op N) := .restrictScalars ℚ ℝ _
  exact exp_add_of_commute (((Commute.refl _).smul_left u).smul_right v)

theorem heat_deriv (N : ℕ) [NeZero N] (u : ℝ) :
    HasDerivAt (heat N) (heat N u * laplace N) u :=
  hasDerivAt_exp_smul_const _ _

theorem line_exp (a : Vertex N) (t : ℝ) :
    exp (t • line a) = forward (move a) t * forward (move (-a)) t := by
  rw [line,smul_add]
  let _ : NormedAlgebra ℚ (Op N) := .restrictScalars ℚ ℝ _
  exact exp_add_of_commute (((inc_commute a (-a)).smul_left t).smul_right t)

theorem line_contract (a : Vertex N) (ht : 0 ≤ t) :
    ‖exp (t • line a)‖ ≤ 1 := by
  rw [line_exp]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (forward_contract (move_norm _) ht)).trans (forward_contract (move_norm _) ht))

theorem line_gradient (a : Vertex N) (ht : 0 ≤ t) :
    Real.sqrt t * ‖increment a * exp (t • line a)‖ ≤ 1 := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,Real.sqrt_zero,zero_mul]; exact zero_le_one
  rw [line_exp,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (forward_contract (move_norm _) ht)))
    (Real.sqrt_nonneg _)).trans (forward_gradient (move_norm _) he)

theorem heat_factor {a b : Vertex N} (he : generator N = line a + line b) (u : ℝ) :
    heat N u = exp ((u*N^2) • line a) * exp ((u*N^2) • line b) := by
  rw [heat,laplace,smul_smul,he,smul_add]
  let _ : NormedAlgebra ℚ (Op N) := .restrictScalars ℚ ℝ _
  exact exp_add_of_commute (((line_commute a b).smul_left _).smul_right _)

theorem heat_contract (N : ℕ) [NeZero N] (hu : 0 ≤ u) : ‖heat N u‖ ≤ 1 := by
  rw [heat_factor (a := axis 0) (b := axis 1) rfl]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (line_contract _ (by positivity))).trans (line_contract _ (by positivity)))

omit [NeZero N] in
theorem step_axis (i : Fin 2) : step (axis (n := N) i) := ⟨i,Or.inl rfl⟩

omit [NeZero N] in
theorem step_neg (i : Fin 2) : step (-axis (n := N) i) := ⟨i,Or.inr rfl⟩

theorem step.split {a : Vertex N} (ha : step a) :
    ∃ b, generator N = line a + line b := by
  obtain ⟨i,hi⟩ := ha
  have he : line (axis (n := N) i) = line a := by
    rcases hi with rfl|rfl
    · rfl
    rw [line,line,neg_neg,add_comm]
  rw [← he]
  fin_cases i
  · exact ⟨axis 1,rfl⟩
  exact ⟨axis 0,add_comm ..⟩

theorem step.gradient {a : Vertex N} (ha : step a) (hu : 0 ≤ u) :
    Real.sqrt u * ‖diff a * heat N u‖ ≤ 1 := by
  obtain ⟨b,he⟩ := ha.split
  have ht : 0 ≤ u*(N:ℝ)^2 := by positivity
  have hh := line_gradient a ht
  rw [Real.sqrt_mul hu,Real.sqrt_sq (Nat.cast_nonneg _)] at hh
  have hnorm (x : Op N) : ‖(N:ℝ) • x‖ = ‖(N:ℝ)‖ * ‖x‖ := norm_smul (N:ℝ) x
  rw [diff,smul_mul_assoc,hnorm,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),
    ← mul_assoc,heat_factor he,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (line_contract b ht))) (by positivity)).trans hh

theorem length_sq (N : ℕ) [NeZero N] (hu : 0 ≤ u) :
    length N u ^ 2 = u + mesh N ^ 2 := Real.sq_sqrt (by positivity)

theorem mesh_le_length (N : ℕ) [NeZero N] (hu : 0 ≤ u) : mesh N ≤ length N u :=
  (sq_le_sq₀ (mesh_pos N).le (length_pos N hu).le).mp (by rw [length_sq N hu]; linarith)

theorem length_le (N : ℕ) [NeZero N] (hu : 0 ≤ u) :
    length N u ≤ Real.sqrt u + mesh N := by
  have hm := mesh_pos N
  apply (sq_le_sq₀ (length_pos N hu).le (by positivity)).mp
  rw [length_sq N hu]
  nlinarith [Real.sq_sqrt hu, mul_nonneg (Real.sqrt_nonneg u) hm.le]

theorem length_le_two (N : ℕ) [NeZero N] (hu : 0 ≤ u) (hu' : u ≤ 1) :
    length N u ≤ 2 := by
  have h : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu'
  exact (length_le N hu).trans (by linarith [mesh_le N])

theorem length_half (N : ℕ) [NeZero N] (hu : 0 ≤ u) :
    length N u ≤ 2 * length N (u / 2) := by
  have hu' : 0 ≤ u/2 := by positivity
  apply (sq_le_sq₀ (length_pos N hu).le (mul_nonneg (by norm_num) (length_pos N hu').le)).mp
  rw [length_sq N hu, mul_pow,length_sq N hu']
  nlinarith [sq_nonneg (mesh N)]

theorem diff_norm (a : Vertex N) : mesh N * ‖diff a‖ ≤ 2 := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hnorm (x : Op N) : ‖(N:ℝ) • x‖ = ‖(N:ℝ)‖ * ‖x‖ := norm_smul (N:ℝ) x
  rw [diff,hnorm,Real.norm_eq_abs,abs_of_pos hn,mesh,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  exact inc_norm a

theorem step.gradient_est {a : Vertex N} (ha : step a) (hu : 0 ≤ u) :
    length N u * ‖diff a * heat N u‖ ≤ 3 := by
  refine (mul_le_mul_of_nonneg_right (length_le N hu) (norm_nonneg _)).trans ?_
  rw [add_mul]
  have h := (mul_le_mul_of_nonneg_left ((norm_mul_le (diff a) (heat N u)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (heat_contract N hu))) (mesh_pos N).le).trans
      (diff_norm a)
  linarith [ha.gradient hu]

end KS.SpatialHeat
