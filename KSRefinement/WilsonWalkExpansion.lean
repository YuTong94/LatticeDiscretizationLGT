import KSRefinement.WilsonRectangleSum

/-!
# A first-order expansion along concatenated coordinate segments

One more segment contributes its first difference at the starting
point. The transport of the other linear terms costs at most a
second difference times the product of the two segment lengths.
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
variable {p q d : ℕ} (U : Config N)

def travel (U : Config N) (i : Fin 2) (p : ℕ) (X : Section N) : Section N :=
  fun y => walk U y i p X

omit [NeZero N] in
theorem travel_add (X Y : Section N) (p : ℕ) :
    travel U i p (X+Y) = travel U i p X + travel U i p Y := funext fun _ => carry_add ..

omit [NeZero N] in
theorem travel_sub (X Y : Section N) (p : ℕ) :
    travel U i p (X-Y) = travel U i p X - travel U i p Y := funext fun _ => carry_sub ..

omit [NeZero N] in
theorem travel_smul (X : Section N) (p : ℕ) (c : ℝ) :
    travel U i p (c • X) = c • travel U i p X := funext fun _ => carry_smul ..

theorem travel_bound (X : Section N) (p : ℕ) :
    ‖travel U i p X‖ ≤ ‖X‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  fun y => walk_norm i y U X p

def linearStep (U : Config N) (i : Fin 2) (p : ℕ) (X : Section N) :=
  ((p:ℝ)*mesh N) • plus U i X

theorem Second.expand {U : Config N} (h : Second U X K L J) (hp : p*mesh N ≤ B)
    (i : Fin 2) :
    ‖travel U i p X - X - linearStep U i p X‖ ≤ B^2*J := by
  have hm := mesh_pos N
  have hj := (h.slope i).nonneg'
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro y
  exact (walk_taylor i y U X p ((h.slope i).slope i)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) hj)

theorem Second.linear_cost {U : Config N} (h : Second U X K L J)
    (hp : p*mesh N ≤ B) (hq : q*mesh N ≤ B) (i j : Fin 2) :
    ‖travel U i p (linearStep U j q X) - linearStep U j q X‖ ≤ B^2*J := by
  have hm := mesh_pos N
  have hj := (h.slope j).nonneg'
  rw [linearStep,travel_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have he : ‖travel U i p (plus U j X) - plus U j X‖ ≤ p*(mesh N*J) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun y =>
      walk_sub i y U _ p ((h.slope j).slope i)
  rw [sq,mul_assoc B B]
  rw [← mul_assoc] at he
  have hb := (mul_nonneg (Nat.cast_nonneg _) hm.le).trans hp
  exact mul_le_mul hq (he.trans (mul_le_mul_of_nonneg_right hp hj)) (norm_nonneg _) hb


theorem expand_step {U : Config N} (h : Second U X K L J) (hp : p*mesh N ≤ B)
    (i : Fin 2) {R Y : Section N} (he : ‖Y-X-R‖ ≤ A)
    (hr : ‖travel U i p R - R‖ ≤ C) :
    ‖travel U i p Y - X - (linearStep U i p X + R)‖ ≤ A+B^2*J+C := by
  have hd := (travel_bound i U (Y-X-R) p).trans he
  rw [travel_sub,travel_sub] at hd
  have ht := h.expand hp i
  refine le_trans ?_ (add_le_add (add_le_add hd ht) hr)
  apply le_trans _ (norm_add_le .. |>.trans
    (add_le_add (norm_add_le ..) le_rfl))
  exact le_of_eq (congrArg norm (by abel))

theorem expand_pair {U : Config N} (h : Second U X K L J) (hp : p*mesh N ≤ B)
    (hq : q*mesh N ≤ B) (i j : Fin 2) :
    ‖travel U i p (travel U j q X) - X - (linearStep U i p X + linearStep U j q X)‖ ≤
      3*(B^2*J) :=
  (expand_step h hp i (h.expand hq j) (h.linear_cost hp hq i j)).trans_eq (by ring)

theorem expand_triple {U : Config N} (h : Second U X K L J) (hd : d*mesh N ≤ B)
    (hp : p*mesh N ≤ B) (hq : q*mesh N ≤ B) (i j l : Fin 2) :
    ‖travel U i d (travel U j p (travel U l q X)) - X -
      (linearStep U i d X + (linearStep U j p X + linearStep U l q X))‖ ≤ 6*(B^2*J) := by
  have he := add_le_add (h.linear_cost hd hp i j) (h.linear_cost hd hq i l)
  refine (expand_step (C := B^2*J+B^2*J) h hd i (expand_pair h hp hq j l) ?_).trans_eq ?_
  · rw [travel_add,add_sub_add_comm]
    exact (norm_add_le ..).trans he
  ring

end KS.WilsonHeat
