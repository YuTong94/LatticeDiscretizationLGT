import KSRefinement.SpatialSemigroup
import KSRefinement.TorusGrowth

/-!
# Periodic spatial distance and displacements of opposite walks
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y a b : Vertex N} {u t r C : ℝ}

def cells (x y : Vertex N) := max (cyclic x.1 y.1) (cyclic x.2 y.2)
def separation (x y : Vertex N) := mesh N * cells x y

omit [NeZero N] in
theorem cells_comm (x y : Vertex N) : cells x y = cells y x := by
  rw [cells,cells,cyclic_comm x.1,cyclic_comm x.2]

omit [NeZero N] in
theorem cells_nonneg (x y : Vertex N) : 0 ≤ cells x y :=
  (Nat.cast_nonneg _).trans (le_max_left ..)

omit [NeZero N] in
theorem cells_self (x : Vertex N) : cells x x = 0 := by simp [cells,cyclic_self]

omit [NeZero N] in
theorem cells_translate (x y z : Vertex N) : cells (x+z) (y+z) = cells x y := by
  simp [cells,cyclic]

omit [NeZero N] in
theorem cells_triangle (x y z : Vertex N) : cells x z ≤ cells x y + cells y z :=
  max_le ((cyclic_triangle _ y.1 _).trans (add_le_add (le_max_left ..) (le_max_left ..)))
    ((cyclic_triangle _ y.2 _).trans (add_le_add (le_max_right ..) (le_max_right ..)))

theorem separation_nonneg (x y : Vertex N) : 0 ≤ separation x y :=
  mul_nonneg (mesh_pos N).le (cells_nonneg _ _)

omit [NeZero N] in
theorem separation_comm (x y : Vertex N) : separation x y = separation y x := by
  rw [separation,separation,cells_comm]

theorem separation_triangle (x y z : Vertex N) :
    separation x z ≤ separation x y + separation y z := by
  rw [separation,separation,separation,← mul_add]
  exact mul_le_mul_of_nonneg_left (cells_triangle ..) (mesh_pos N).le

omit [NeZero N] in
theorem step.neg (ha : step a) : step (-a) := by
  obtain ⟨i,rfl|rfl⟩ := ha
  · exact step_neg i
  rw [neg_neg]
  exact step_axis i

theorem step.cells_one (ha : step a) : cells a 0 ≤ 1 := by
  have h : cyclic (1 : ZMod N) 0 ≤ 1 := by
    have e : ((1:ℕ) : ZMod N).val ≤ 1 := by rw [ZMod.val_natCast]; exact Nat.mod_le ..
    rw [Nat.cast_one] at e
    rw [cyclic,sub_zero,ZMod.valMinAbs_natAbs_eq_min]
    exact_mod_cast (min_le_left ..).trans e
  have hg : cyclic (-1 : ZMod N) 0 ≤ 1 := by
    simpa [cyclic,ZMod.natAbs_valMinAbs_neg] using h
  obtain ⟨i,rfl|rfl⟩ := ha <;> fin_cases i <;>
    simp [cells,axis,cyclic_self,h,hg]

theorem step.walk (ha : step a) (x : Vertex N) (n : ℕ) :
    cells (x+n • a) x ≤ n := by
  induction n with
  | zero => simp [cells_self]
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_comm (x + n • a)]
    refine (cells_triangle _ (x+n • a) _).trans ?_
    rw [add_comm (n:ℝ)]
    exact add_le_add (by simpa only [zero_add] using
      (cells_translate a 0 (x+n • a)).trans_le ha.cells_one) ih

theorem step.opposite (ha : step a) (x : Vertex N) (m n : ℕ) :
    cells (x + m • a + n • (-a)) x ≤ |(m:ℝ)-n| := by
  rcases le_total n m with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_smul,smul_neg,show x + (n • a + d • a) + -(n • a) = x + d • a by abel,
      Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
    exact ha.walk x d
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_smul,smul_neg m,show x + m • a + (-(m • a) + d • (-a)) = x + d • (-a) by abel,
    Nat.cast_add,sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  exact ha.neg.walk x d

theorem step.pair (ha : step a) : ∃ b, step b ∧ generator N = line a + line b := by
  obtain ⟨i,hi⟩ := ha
  have he : line (axis (n := N) i) = line a := by
    rcases hi with rfl|rfl
    · rfl
    rw [line,line,neg_neg,add_comm]
  rw [← he]
  fin_cases i
  · exact ⟨axis 1,step_axis _,rfl⟩
  exact ⟨axis 0,step_axis _,add_comm ..⟩

end KS.SpatialHeat
