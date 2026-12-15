import KSRefinement.CovariantRemainder

/-!
# Bounds for the first two differentiated forcing terms

Each estimate is linear in the highest difference. The displayed
coefficients are independent of the spatial period.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}

theorem Second.backward (h : Second U X A B C) (hk : ‖curv U‖ ≤ K) (i : Fin 2) :
    First U (minus U i X) B (C+2*K*B) := by
  rw [minus_plus]
  exact ((h.slope i).down hk i).neg

theorem Second.wind (h : Second U (curv U) K L J) (i : Fin 2) :
    First U (wind U i) L (J+2*K*L) := by
  unfold WilsonHeat.wind
  split
  · exact h.skew.backward h.base.size 1
  exact (h.skew.backward h.base.size 0).neg

theorem Second.crossLine (h : Second U (curv U) K L J) (i j : Fin 2) :
    First U (crossLine U i j (curv U)) (6*K*L+8*K^3)
      (6*K*J+6*L^2+68*K^2*L+88*K^4) :=
  ((((h.cross_curv i j).backward h.base.size j).neg).sub
    (((h.backward h.base.size j).cross h.base i j).down h.base.size j)).mono
      (le_of_eq (by ring)) (le_of_eq (by ring))

theorem First.bracket (h : First U X A B) (g : First U Y D E) :
    First U (bracket X Y) (2*A*D) (2*B*D + 2*A*E) :=
  ((h.mul g).sub (g.mul h)).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Second.correction (h : Second U (curv U) K L J) (i : Fin 2) :
    First U (correction U i (curv U)) (14*K*L+16*K^3)
      (14*K*J+14*L^2+144*K^2*L+176*K^4) :=
  (((h.crossLine i 0).add (h.crossLine i 1)).add
    ((h.wind i).bracket (h.base.up h.base.size i))).mono
      (le_of_eq (by ring)) (le_of_eq (by ring))

def source₁ (U : Config N) (i : Fin 2) :=
  derived U i (curv U) (source U (curv U))

def source₂ (U : Config N) (i j : Fin 2) :=
  derived U j (plus U i (curv U)) (source₁ U i)

theorem Second.first_bound (h : Second U (curv U) K L J) (i : Fin 2) :
    First U (source₁ U i) (38*K*L+28*K^3)
      (38*K*J+38*L^2+228*K^2*L+268*K^4) :=
  ((h.source.slope i).add (h.correction i)).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem First.crossLine_bound (h : First U X A B) (hk : First U (curv U) K L) (i j : Fin 2) :
    ‖crossLine U i j X‖ ≤ 2*L*A + 4*K*B + 8*K^2*A := by
  rw [crossLine]
  refine (norm_sub_le ..).trans ?_
  rw [norm_neg,minus_norm,down_norm]
  have hb : ‖minus U j X‖ ≤ B := (minus_norm ..).le.trans (h.slope j)
  exact (add_le_add ((h.cross hk i j).slope j) (cross_bound hk.size hb i j)).trans_eq (by ring)

theorem Second.correction_bound (h : Second U (curv U) K L J) (i j : Fin 2) :
    ‖WilsonHeat.correction U j (plus U i (curv U))‖ ≤ 6*L^2+8*K*J+16*K^2*L := by
  have hg := h.slope i
  have hb := (h.wind j).bracket (hg.up h.base.size j)
  rw [WilsonHeat.correction,crossLap]
  refine (norm_add_le ..).trans ?_
  exact (add_le_add ((norm_add_le ..).trans (add_le_add (hg.crossLine_bound h.base j 0)
    (hg.crossLine_bound h.base j 1))) hb.size).trans_eq (by ring)

theorem Second.second_bound (h : Second U (curv U) K L J) (i j : Fin 2) :
    ‖source₂ U i j‖ ≤ 46*K*J+44*L^2+244*K^2*L+268*K^4 := by
  rw [source₂,derived]
  exact (norm_add_le ..).trans ((add_le_add ((h.first_bound i).slope j)
    (h.correction_bound i j)).trans_eq (by ring))


theorem First.extend (h : First U X A B) : Second U X A B (2*N*B) :=
  ⟨h,fun i => ⟨h.slope i,fun j =>
    (norm_plus U j _).trans (mul_le_mul_of_nonneg_left (h.slope i) (by positivity))⟩⟩

theorem bound_source (h : ‖curv U‖ ≤ K) : ‖source U (curv U)‖ ≤ 12*K^2 := by
  have he : First U (curv U) K (2*N*K) :=
    ⟨h,fun i => (norm_plus U i _).trans (mul_le_mul_of_nonneg_left h (by positivity))⟩
  exact he.extend.source.base.size

theorem First.bound_source₁ (h : First U (curv U) K L) (i : Fin 2) :
    ‖source₁ U i‖ ≤ 28*K^3 + 38*K*L := by
  rw [add_comm]
  exact (h.extend.first_bound i).size

theorem Second.bound_source₂ (h : Second U (curv U) K L J) (i j : Fin 2) :
    ‖source₂ U i j‖ ≤ (44*L^2+244*K^2*L+268*K^4) + 46*K*J :=
  (h.second_bound i j).trans_eq (by ring)

end KS.WilsonHeat
