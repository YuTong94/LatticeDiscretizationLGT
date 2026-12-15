import KSRefinement.CovariantBernstein

/-!
# A bound affine in the maximum of the Bernstein energy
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

theorem profile_gradient (hm : ∀ y, profile U X r y ≤ W) (hr : 0 < r) (i : Fin 2) :
    ‖plus U i X‖ ≤ Real.sqrt (W/r) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun y => ?_
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hr,mul_comm]
  exact (profile_slope i y U X hr.le).trans (hm y)

def forcingCost (A B S : ℝ) := 2*B*A + 4*S^2

def forcingRate (C : ℝ) := 2 + 4*C^2

def ceiling (A B S : ℝ) := 2*(1+A^2+forcingCost A B S)

theorem ceiling_one (ha : 0 ≤ A) (hb : 0 ≤ B) (S : ℝ) : 1 ≤ ceiling A B S := by
  have hh : 0 ≤ forcingCost A B S := by unfold forcingCost; positivity
  unfold ceiling
  linarith [sq_nonneg A]

theorem weighted_source {p z : ℝ} (hr : 0 ≤ r) (h₁ : r ≤ 1) (hp : r*p^2 ≤ W)
    (hl : r*L^2 = W) (hz : z ≤ S+C*L) (hz₀ : 0 ≤ z) :
    r*(p^2+z^2) ≤ W + (2*S^2+2*C^2*W) := by
  have he : z^2 ≤ 2*S^2+2*C^2*L^2 := by
    linarith only [pow_le_pow_left₀ hz₀ hz 2,sq_nonneg (S-C*L)]
  have hs := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*S^2)
  have hm := mul_le_mul_of_nonneg_left he hr
  have hc := congrArg (fun t => 2*C^2*t) hl
  dsimp only at hc
  linarith only [hs,hm,hc,hp]

theorem profile_differential (ha : ‖X‖ ≤ A) (hb : ‖Y‖ ≤ B)
    (hr : 0 < r) (h₁ : r ≤ 1) (hm : ∀ y, profile U X r y ≤ profile U X r x)
    (hR : ∀ i, ‖R i‖ ≤ S + C*Real.sqrt (profile U X r x / r)) :
    profileRate U X Y R r x ≤ forcingCost A B S + forcingRate C * profile U X r x := by
  have hw := profile_nn x U X hr.le
  have hl : r*Real.sqrt (profile U X r x / r)^2 = profile U X r x := by
    rw [Real.sq_sqrt (div_nonneg hw hr.le),mul_div_cancel₀ _ hr.ne']
  have he (i : Fin 2) := weighted_source hr.le h₁ (profile_slope i x U X hr.le)
    hl ((norm_le_pi_norm (R i) x).trans (hR i)) (norm_nonneg _)
  have hp : 2*‖Y x‖*‖X x‖ ≤ 2*B*A := by
    have h₀ := (norm_nonneg _).trans hb
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((norm_le_pi_norm Y x).trans hb) zero_le_two)
      ((norm_le_pi_norm X x).trans ha) (norm_nonneg _) (mul_nonneg zero_le_two h₀)
  unfold forcingCost forcingRate
  exact (profile_peak x hr.le hm R Y).trans
    ((add_le_add (add_le_add hp (he 0)) (he 1)).trans_eq (by ring))

end KS.WilsonHeat
