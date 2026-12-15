import KSRefinement.CovariantBounds
import KSRefinement.CovariantSource

/-!
# Two derivatives on transported quaternion sections
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}

theorem First.cross (h : First U X A B) (hk : First U (curv U) K L) (i j : Fin 2) :
    First U (cross U i j X) (2*K*A) (2*L*A + 2*K*B + 8*K^2*A) := by
  have hp : First U (curvatureAction U X) (2*K*A) (2*L*A + 2*K*B + 8*K^2*A) :=
    ((hk.mul ((h.up hk.size 0).up hk.size 1)).sub
      (((h.up hk.size 1).up hk.size 0).mul hk)).mono
        (le_of_eq (by ring)) (le_of_eq (by ring))
  have he (k : Fin 2) : First U (WilsonHeat.cross U k k X) (2*K*A)
      (2*L*A + 2*K*B + 8*K^2*A) := by
    rw [cross_diag]
    exact (First.zero U).mono hp.nonneg hp.nonneg'
  fin_cases i <;> fin_cases j
  · exact he _
  · exact cross_xy U X ▸ hp
  · exact cross_yx U X ▸ hp.neg
  exact he _

theorem First.reduce (h : First U X A B) :
    First U ((N:ℝ)⁻¹ • X) A B :=
  (h.smul (inv_nonneg.mpr (Nat.cast_nonneg _))).mono
    (mul_le_of_le_one_left h.nonneg (mesh_unit _))
    (mul_le_of_le_one_left h.nonneg' (mesh_unit _))

structure Second (U : Config N) (X : Section N) (A B C : ℝ) : Prop where
  base : First U X A B
  slope : ∀ i, First U (plus U i X) B C

theorem Second.mono (h : Second U X A B C) (ha : A ≤ D) (hb : B ≤ E) (hc : C ≤ F) :
    Second U X D E F := ⟨h.base.mono ha hb,fun i => (h.slope i).mono hb hc⟩

theorem Second.add (h : Second U X A B C) (g : Second U Y D E F) :
    Second U (X+Y) (A+D) (B+E) (C+F) := by
  refine ⟨h.base.add g.base,fun i => ?_⟩
  rw [map_add]; exact (h.slope i).add (g.slope i)

theorem Second.sub (h : Second U X A B C) (g : Second U Y D E F) :
    Second U (X-Y) (A+D) (B+E) (C+F) := by
  refine ⟨h.base.sub g.base,fun i => ?_⟩
  rw [map_sub]; exact (h.slope i).sub (g.slope i)

theorem Second.neg (h : Second U X A B C) : Second U (-X) A B C :=
  ⟨h.base.neg,fun i => by rw [map_neg]; exact (h.slope i).neg⟩

theorem Second.zero (U : Config N) : Second U 0 0 0 0 :=
  ⟨First.zero U,fun _ => by rw [map_zero]; exact First.zero _⟩

theorem Second.smul (h : Second U X A B C) {r : ℝ} (hr : 0 ≤ r) :
    Second U (r • X) (r*A) (r*B) (r*C) :=
  ⟨h.base.smul hr,fun i => by rw [map_smul]; exact (h.slope i).smul hr⟩

theorem Second.starred (h : Second U X A B C) : Second U (star X) A B C :=
  ⟨h.base.starred,fun i => by rw [plus_star]; exact (h.slope i).starred⟩

theorem Second.skew (h : Second U X A B C) : Second U (skew X) A B C :=
  ((h.sub h.starred).smul (by norm_num : (0:ℝ) ≤ 1/2)).mono (le_of_eq (by ring))
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Second.mul (h : Second U X A B C) (g : Second U Y D E F) (hk : ‖curv U‖ ≤ K) :
    Second U (X*Y) (A*D) (B*D + A*E) (C*D + 2*B*E + A*F + 2*K*B*D) := by
  refine ⟨h.base.mul g.base,fun i => ?_⟩
  rw [plus_mul]
  exact (((h.slope i).mul (g.base.up hk i)).add
    (h.base.mul (g.slope i))).mono le_rfl (le_of_eq (by ring))

theorem Second.up (h : Second U X A B C) (hk : First U (curv U) K L) (i : Fin 2) :
    Second U (up U i X) A (B+2*K*A) (C+4*K*B+2*L*A+12*K^2*A) := by
  refine ⟨h.base.up hk.size i,fun j => ?_⟩
  rw [plus_up]
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (sq_nonneg K)) h.base.nonneg
  exact (((h.slope j).up hk.size i).add (h.base.cross hk j i).reduce).mono le_rfl
    (by linarith only [hn])

theorem Second.down (h : Second U X A B C) (hk : First U (curv U) K L) (i : Fin 2) :
    Second U (down U i X) A (B+2*K*A) (C+4*K*B+2*L*A+16*K^2*A) := by
  refine ⟨h.base.down hk.size i,fun j => ?_⟩
  rw [plus_down]
  exact (((h.slope j).down hk.size i).sub
    ((((h.base.down hk.size i).cross hk j i).down hk.size i).reduce)).mono le_rfl
      (le_of_eq (by ring))

end KS.WilsonHeat
