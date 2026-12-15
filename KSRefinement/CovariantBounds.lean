import KSRefinement.CovariantCommute

/-!
# Bounds on sections and their first covariant differences
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}

structure First (U : Config N) (X : Section N) (A B : ℝ) : Prop where
  size : ‖X‖ ≤ A
  slope : ∀ i, ‖plus U i X‖ ≤ B

theorem First.nonneg (h : First U X A B) : 0 ≤ A := (norm_nonneg _).trans h.size

theorem First.nonneg' (h : First U X A B) : 0 ≤ B := (norm_nonneg _).trans (h.slope 0)

theorem First.mono (h : First U X A B) (ha : A ≤ D) (hb : B ≤ E) :
    First U X D E := ⟨h.size.trans ha,fun i => (h.slope i).trans hb⟩

theorem First.zero (U : Config N) : First U 0 0 0 :=
  ⟨norm_zero.le,fun _ => by rw [map_zero,norm_zero]⟩

theorem First.add (h : First U X A B) (g : First U Y D E) :
    First U (X+Y) (A+D) (B+E) := by
  refine ⟨(norm_add_le ..).trans (add_le_add h.size g.size),fun i => ?_⟩
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add (h.slope i) (g.slope i))

theorem First.neg (h : First U X A B) : First U (-X) A B := by
  exact ⟨by rw [norm_neg]; exact h.size,fun i => by rw [map_neg,norm_neg]; exact h.slope i⟩

theorem First.sub (h : First U X A B) (g : First U Y D E) :
    First U (X-Y) (A+D) (B+E) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem First.starred (h : First U X A B) : First U (star X) A B := by
  refine ⟨by rw [norm_star]; exact h.size,fun i => ?_⟩
  rw [plus_star,norm_star]
  exact h.slope _

theorem First.smul (h : First U X A B) {r : ℝ} (hr : 0 ≤ r) :
    First U (r • X) (r*A) (r*B) := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left h.size hr
  intro i
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (h.slope _) hr

theorem First.mul (h : First U X A B) (g : First U Y D E) :
    First U (X*Y) (A*D) (B*D+A*E) := by
  refine ⟨(norm_mul_le ..).trans (mul_le_mul h.size g.size (norm_nonneg _) h.nonneg),?_⟩
  intro i
  rw [plus_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans ?_)
    ((norm_mul_le ..).trans ?_))
  · rw [up_norm]
    exact mul_le_mul (h.slope i) g.size (norm_nonneg _) h.nonneg'
  exact mul_le_mul h.size (g.slope i) (norm_nonneg _) h.nonneg

theorem cross_bound (hK : ‖curv U‖ ≤ K) (h : ‖X‖ ≤ A) (i j : Fin 2) :
    ‖cross U i j X‖ ≤ 2*K*A := by
  have hk := (norm_nonneg _).trans hK
  have ha := (norm_nonneg _).trans h
  have he : ‖curvatureAction U X‖ ≤ 2*K*A := by
    rw [curvatureAction,show 2*K*A = K*A+A*K by ring]
    refine (norm_sub_le ..).trans (add_le_add ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · rw [up_norm,up_norm]
      exact mul_le_mul hK h (norm_nonneg _) hk
    rw [up_norm,up_norm]
    exact mul_le_mul h hK (norm_nonneg _) ha
  have hd (k : Fin 2) : ‖cross U k k X‖ ≤ 2*K*A := by
    rw [cross_diag,norm_zero]
    positivity
  fin_cases i <;> fin_cases j
  · exact hd 0
  · exact (cross_xy U X ▸ he)
  · exact (cross_yx U X ▸ (show ‖-curvatureAction U X‖ ≤ 2*K*A by rwa [norm_neg]))
  exact hd 1

theorem mesh_unit (N : ℕ) [NeZero N] : (N:ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))

theorem First.up (h : First U X A B) (hK : ‖curv U‖ ≤ K) (i : Fin 2) :
    First U (up U i X) A (B+2*K*A) := by
  refine ⟨by rw [up_norm]; exact h.size,fun j => ?_⟩
  rw [plus_up]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [up_norm]; exact h.slope _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mesh_unit _)).trans (cross_bound hK h.size _ _)

theorem First.down (h : First U X A B) (hK : ‖curv U‖ ≤ K) (i : Fin 2) :
    First U (down U i X) A (B+2*K*A) := by
  refine ⟨by rw [down_norm]; exact h.size,fun j => ?_⟩
  rw [plus_down]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [down_norm]; exact h.slope _
  rw [norm_smul,down_norm,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (mesh_unit _)).trans
  exact cross_bound hK ((down_norm ..).le.trans h.size) _ _

end KS.WilsonHeat
