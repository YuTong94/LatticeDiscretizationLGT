import KSRefinement.WilsonTileAverage

/-!
# Comparing forward covariant differences of the two curvatures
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
variable {p q d : ℕ}

def read (M m : ℕ) [NeZero M] : Section N →L[ℝ] Section M :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (aligned N m y)

omit [NeZero N] in
theorem read_apply (X : Section N) (m : ℕ) (z : Vertex M) :
    read M m X z = X (aligned N m z) := rfl

theorem read_bound (X : Section N) (M m : ℕ) [NeZero M] : ‖read M m X‖ ≤ ‖X‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm X _

omit [NeZero M] in
theorem ratio_ne (hn : N = M*m) : m ≠ 0 := by
  intro h
  rw [h,mul_zero] at hn
  exact NeZero.ne _ hn

omit [NeZero N] in
theorem read_up (hn : N = M*m) (U : Config N) (X : Section N) (i : Fin 2) :
    up (block M m U) i (read M m X) = read M m (travel U i m X) := by
  funext y
  rw [up_apply,read_apply,aligned_add hn,aligned_axis hn]
  rfl

omit [NeZero N] in
theorem read_step (hn : N = M*m) (U : Config N) (X : Section N) (i : Fin 2) :
    up (block M m U) i (read M m X) - read M m X = read M m (travel U i m X - X) := by
  rw [read_up hn,map_sub]

theorem averaged_derivative (hn : N = M*m) (h : Second U X K L J) (i : Fin 2) :
    ‖plus (block M m U) i (read M m (average U m X)) - read M m (plus U i X)‖ ≤
      mesh M*(9*J) := by
  apply le_of_mul_le_mul_left _ (mesh_pos M)
  have he := average_move h (ratio_ne hn) i
  rw [linearStep,mesh_factor hn] at he
  have hs := (read_bound _ M m).trans he
  rw [map_sub,map_smul,← read_step hn,step_size,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (mesh_pos M)] at hs
  exact hs.trans_eq (by ring)

theorem block_average (hn : N = M*m) (hk : ‖curv U‖ ≤ K) :
    ‖curv (block M m U) - read M m (average U m (curv U))‖ ≤ mesh M^2*K^2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun z => ?_
  rw [Pi.sub_apply,read_apply,average_apply]
  exact block_normalized U hn z hk

def consistencyCost (K J : ℝ) := 2*K^2+9*J

theorem block_plus (hn : N = M*m) (h : Second U (curv U) K L J) (i : Fin 2) :
    ‖plus (block M m U) i (curv (block M m U)) - read M m (plus U i (curv U))‖ ≤
      mesh M*consistencyCost K J := by
  have he := averaged_derivative hn h i
  refine (norm_sub_le_norm_sub_add_norm_sub _ (plus (block M m U) i
    (read M m (average U m (curv U)))) _).trans ?_
  rw [← map_sub]
  have hh := (norm_plus (block M m U) i _).trans
    (mul_le_mul_of_nonneg_left (block_average hn h.base.size) (by positivity))
  refine (add_le_add hh he).trans_eq ?_
  have hm : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  unfold consistencyCost mesh
  field_simp
  ring


theorem back_error (U : Config N) (X : Section N) (i : Fin 2) :
    ‖down U i X - X‖ = mesh N * ‖plus U i X‖ := by
  rw [← up_norm U i,map_sub,up_down,norm_sub_rev,step_size,norm_smul,
    Real.norm_eq_abs,abs_of_pos (mesh_pos N)]

theorem back_read (hn : N = M*m) (h : ‖plus U i X‖ ≤ J) :
    ‖down (block M m U) i (read M m X) - read M m X‖ ≤ mesh M*J := by
  rw [← up_norm (block M m U) i,map_sub,up_down,norm_sub_rev,read_step hn]
  refine (read_bound ..).trans ?_
  rw [← mesh_factor hn,mul_assoc]
  have hp := (norm_nonneg _).trans h
  have hm := mesh_pos N
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun y => walk_sub i y U X m h

omit [NeZero M] in
theorem mesh_mono (hn : N = M*m) : mesh N ≤ mesh M := by
  rw [← mesh_factor hn]
  exact le_mul_of_one_le_left (mesh_pos N).le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ratio_ne hn))

theorem block_minus (hn : N = M*m) (h : Second U (curv U) K L J) (i : Fin 2) :
    ‖minus (block M m U) i (curv (block M m U)) - read M m (minus U i (curv U))‖ ≤
      mesh M*(consistencyCost K J + 2*J) := by
  have he := block_plus hn h i
  have ha := back_read i hn ((h.slope i).slope i)
  have hb : ‖down U i (plus U i (curv U)) - plus U i (curv U)‖ ≤ mesh M*J := by
    rw [back_error]
    exact mul_le_mul (mesh_mono hn) ((h.slope i).slope i) (norm_nonneg _) (mesh_pos _).le
  rw [minus_plus,minus_plus,map_neg,neg_sub_neg,norm_sub_rev]
  let X := read M m (plus U i (curv U))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (down (block M m U) i X) _).trans ?_
  rw [← map_sub,down_norm]
  refine (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ X _).trans
    (add_le_add ha (show _ ≤ mesh M*J from ?_)))).trans_eq ?_
  · dsimp only [X]
    rw [← map_sub]
    apply (read_bound ..).trans
    rwa [norm_sub_rev]
  ring

end KS.WilsonHeat
