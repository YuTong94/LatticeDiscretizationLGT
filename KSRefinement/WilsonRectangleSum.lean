import KSRefinement.WilsonDeviation

/-!
# Linearization of an arbitrary rectangular holonomy about the identity
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ}
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {u : ℝ}
open SpatialHeat
variable {D₀ D₁ : ℝ}
open FlowTransfer
variable {M m n l : ℕ} {z : Vertex M}
variable (U : Config N) (w h d : ℕ)

def sweepField (U : Config N) (i : Fin 2) (h : ℕ) (X : Section N) : Section N :=
  fun y => sweep U y i h X

theorem strip_linear (hh : ∀ y, ‖square U y-1‖ ≤ K) :
    Deviation (rect x U 1 h) (sweep U x 1 h (square U - 1)) (h*K) := by
  induction h with
  | zero =>
    rw [rect_flat,Nat.cast_zero,zero_mul,sweep,range_zero,sum_empty]
    exact Deviation.start
  | succ h ih =>
    have he (y : Vertex N) : Deviation (rect y U 1 1) ((square U - 1) y) K := by
      rw [Pi.sub_apply,Pi.one_apply,← rect_unit]
      exact Deviation.single (by rw [rect_unit]; exact hh y)
    rw [rect_up,sweep_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul ((he _).turn _)

theorem rect_linear (hh : ∀ y, ‖square U y-1‖ ≤ K) :
    Deviation (rect x U w h) (sweep U x 0 w (sweepField U 1 h (square U - 1))) (w*(h*K)) := by
  induction w with
  | zero =>
    rw [rect_zero,Nat.cast_zero,zero_mul,sweep,range_zero,sum_empty]
    exact Deviation.start
  | succ w ih =>
    rw [rect_right,sweep_succ,add_comm (sweep ..),Nat.cast_succ,add_mul,one_mul,
      add_comm ((w:ℝ)*_)]
    exact ((strip_linear _ U h hh).turn _).mul ih

theorem block_linear (hn : N = M*m) [NeZero M] (z : Vertex M)
    (hh : ∀ y, ‖square U y-1‖ ≤ K) :
    ‖square (block M m U) z - 1 -
      sweep U (aligned N m z) 0 m (sweepField U 1 m (square U - 1))‖ ≤ (m*(m*K))^2 := by
  rw [block_square hn,rectangle_sides]
  exact (rect_linear _ U m m hh).error


theorem sweep_smul (X : Section N) (c : ℝ) :
    sweep U x i h (c • X) = c • sweep U x i h X := by
  simp only [sweep,walk,Pi.smul_apply,carry_smul,smul_sum]

def tileSum (U : Config N) (m : ℕ) (x : Vertex N) (X : Section N) :=
  sweep U x 0 m (sweepField U 1 m X)

theorem tileSum_smul (X : Section N) (c : ℝ) (m : ℕ) :
    tileSum U m x (c • X) = c • tileSum U m x X := by
  have he : sweepField U 1 m (c • X) = c • sweepField U 1 m X :=
    funext fun y => sweep_smul 1 y U m X c
  rw [tileSum,tileSum,he,sweep_smul]

theorem block_normalized [NeZero N] [NeZero M] (hn : N = M*m) (z : Vertex M)
    (hk : ‖curv U‖ ≤ K) :
    ‖curv (block M m U) z - (m:ℝ)⁻¹^2 • tileSum U m (aligned N m z) (curv U)‖ ≤
      mesh M^2*K^2 := by
  have hp : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro hm; rw [hm,mul_zero] at hn; exact NeZero.ne _ hn)
  have hM : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he : (N:ℝ) = M*m := by exact_mod_cast hn
  have hs : (m:ℝ)⁻¹^2 * (N:ℝ)^2 = (M:ℝ)^2 := by rw [he]; field_simp; ring
  rw [curv_apply,curv,tileSum_smul,smul_smul,hs,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (block_linear U hn z (curv_le_iff.mp hk))
    (sq_nonneg (M:ℝ))).trans_eq ?_
  rw [he,mesh]
  field_simp; ring

end KS.WilsonHeat
