import KSRefinement.WilsonBlockSlope

/-!
# Differentiating a product of fine links along a spatial side

The first covariant difference of the velocity bounds the defect
of replacing the transported sum by its initial value times the length.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {u : ℝ}
open SpatialHeat
variable {D₀ D₁ : ℝ}
open FlowTransfer
variable {M m n l : ℕ} [NeZero M] {z : Vertex M}

def walk (U : Config N) (x : Vertex N) (i : Fin 2) (m : ℕ) (X : Section N) :=
  carry (side U x i m) (X (x+m • axis i))

omit [NeZero N] in
theorem walk_zero (U : Config N) (X : Section N) : walk U x i 0 X = X x := by
  rw [walk,side_zero,carry_one,zero_smul ℕ,add_zero]

theorem walk_step (U : Config N) (X : Section N) (m : ℕ) :
    walk U x i (m+1) X - walk U x i m X =
      mesh N • walk U x i m (plus U i X) := by
  have he := congrFun (step_size i U X) (x+m • axis i)
  rw [Pi.sub_apply,Pi.smul_apply,up_apply] at he
  rw [walk,walk,walk,side_succ,carry_comp,succ_nsmul,← add_assoc,← carry_sub,he,carry_smul]

theorem walk_norm (U : Config N) (X : Section N) (m : ℕ) :
    ‖walk U x i m X‖ ≤ ‖X‖ := by
  rw [walk,carry_norm]
  exact norm_le_pi_norm _ _

theorem walk_sub (U : Config N) (X : Section N) (m : ℕ) (hb : ‖plus U i X‖ ≤ B) :
    ‖walk U x i m X - X x‖ ≤ m*(mesh N*B) := by
  induction m with
  | zero => rw [walk_zero,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  | succ m ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (walk U x i m X) _).trans ?_
    rw [walk_step,norm_smul,Real.norm_eq_abs,abs_of_pos (mesh_pos _),Nat.cast_succ,
      add_mul,one_mul,add_comm]
    exact add_le_add ih (mul_le_mul_of_nonneg_left ((walk_norm ..).trans hb) (mesh_pos N).le)

def sweep (U : Config N) (x : Vertex N) (i : Fin 2) (m : ℕ) (X : Section N) :=
  ∑ d ∈ range m, walk U x i d X

omit [NeZero N] in
theorem sweep_succ (U : Config N) (X : Section N) (m : ℕ) :
    sweep U x i (m+1) X = sweep U x i m X + walk U x i m X :=
  sum_range_succ ..

theorem sweep_bound (U : Config N) (X : Section N) (m : ℕ) (hb : ‖plus U i X‖ ≤ B) :
    ‖sweep U x i m X - (m:ℝ) • X x‖ ≤ m*(m*(mesh N*B)) := by
  have h₀ := (norm_nonneg _).trans hb
  have he : (m:ℝ) • X x = ∑ _d ∈ range m, X x := by
    rw [sum_const,card_range,Nat.cast_smul_eq_nsmul]
  rw [sweep,he,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  refine (sum_le_sum (g := fun _ => (m:ℝ)*(mesh N*B)) ?_).trans_eq ?_
  · intro d hd
    exact (walk_sub i x U X d hb).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hd).le)
        (mul_nonneg (mesh_pos N).le h₀))
  rw [sum_const,card_range,nsmul_eq_mul]

theorem Motion.side_moves (h : Motion V ((N:ℝ)^2) s t) (x : Vertex N) (i : Fin 2) (m : ℕ) :
    Moves (fun u => side (V u) x i m)
      (sweep (V t) x i m (wind (V t) i)) (mesh N) s t := by
  induction m with
  | zero =>
    simp only [side_zero,sweep,range_zero,sum_empty,Moves,zero_mul,smul_zero]
    exact (hasDerivAt_const ..).hasDerivWithinAt
  | succ m ih =>
    simp only [side_succ,sweep_succ]
    exact ih.mul (h.velocity _ _)

end KS.WilsonHeat
