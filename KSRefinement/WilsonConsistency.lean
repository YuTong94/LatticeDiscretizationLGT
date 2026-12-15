import KSRefinement.WilsonRestriction

/-!
# Consistency of the coarse Wilson flow with a blocked fine trajectory

The rate defect at a coarse link costs two powers of the coarse
spacing in the ambient quaternion norm. One power remains after
passing to the physical connection variables.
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

omit [NeZero N] in
theorem skew_sub (X Y : Section N) : skew (X-Y) = skew X - skew Y := by
  simp only [skew,star_sub,smul_sub]
  abel

theorem skew_bound (X : Section N) : ‖skew X‖ ≤ ‖X‖ := by
  rw [skew,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [norm_star]
  ring

theorem minus_skew (U : Config N) (X : Section N) (i : Fin 2) :
    minus U i (skew X) = skew (minus U i X) := by
  rw [skew,map_smul,map_sub,minus_plus,minus_plus,plus_star,down_star,skew,star_neg]

omit [NeZero N] in
theorem read_skew (M m : ℕ) [NeZero M] (X : Section N) :
    read M m (skew X) = skew (read M m X) := rfl

theorem block_wind (hn : N = M*m) (h : Second U (curv U) K L J) (i : Fin 2) :
    ‖wind (block M m U) i - read M m (wind U i)‖ ≤ mesh M*(consistencyCost K J + 2*J) := by
  have hh (j : Fin 2) :
      ‖minus (block M m U) j (skew (curv (block M m U))) -
        read M m (minus U j (skew (curv U)))‖ ≤ mesh M*(consistencyCost K J+2*J) := by
    rw [minus_skew,minus_skew,read_skew,← skew_sub]
    exact (skew_bound _).trans (block_minus hn h j)
  rw [wind,wind]
  split
  · exact hh _
  rw [map_neg,neg_sub_neg,norm_sub_rev]
  exact hh _

def rateCost (K L J : ℝ) := J+2*K*L + (consistencyCost K J+2*J)

theorem block_rate (hn : N = M*m) (h : Second U (curv U) K L J)
    (z : Vertex M) (i : Fin 2) :
    ‖blockRate U m (aligned N m z) i - mesh M • wind (block M m U) i z‖ ≤
      mesh M^2 * rateCost K L J := by
  have hw := (norm_le_pi_norm _ z).trans (block_wind hn h i)
  rw [Pi.sub_apply,read_apply] at hw
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mesh M • wind U i (aligned N m z)) _).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (mesh_pos M),norm_sub_rev (wind U i _)]
  exact (add_le_add (h.blockRate hn _ _) (mul_le_mul_of_nonneg_left hw
    (mesh_pos M).le)).trans_eq (by unfold rateCost; ring)

def CloseMotion (V : ℝ → Config N) (C : ℝ) (s : Set ℝ) (t : ℝ) :=
  ∀ x i, ∃ q : Quat, HasDerivWithinAt (fun u => (V u x i : Quat)) q s t ∧
    ‖q - mesh N • (wind (V t) i x * (V t x i : Quat))‖ ≤ mesh N^2 * C

theorem Motion.consistency (h : Motion V ((N:ℝ)^2) s t) (hn : N = M*m)
    (hk : Second (V t) (curv (V t)) K L J) :
    CloseMotion (fun u => block M m (V u)) (rateCost K L J) s t := by
  intro y k
  refine ⟨_,h.block_deriv y k m,?_⟩
  dsimp only
  rw [← smul_mul_assoc,← sub_mul,norm_mul,Block.norm_unit,mul_one]
  exact block_rate hn hk y k

theorem Evolves.consistency (h : Evolves V ((N:ℝ)^2) a) (hn : N = M*m)
    (hK : K ≤ (N:ℝ)^2) (h₀ : ‖curv (V a)‖ ≤ K)
    (hs : short (46*K) r) (ht : a+2*r ≤ t) :
    let L := firstCost K r
    let J := secondCost K L r
    CloseMotion (fun u => block M m (V u)) (rateCost K L J) (Ici a) t :=
  (h t (show a ≤ t by linarith [hs.1])).consistency hn (h.smooth hK h₀ hs ht)

end KS.WilsonHeat
