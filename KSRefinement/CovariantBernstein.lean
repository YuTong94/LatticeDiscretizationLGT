import KSRefinement.CovariantDissipation

/-!
# A weighted local energy for Bernstein's argument

The time derivative of the weight cancels the positive cost of
the two forward differences against the dissipation of the section.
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

def profile (U : Config N) (X : Section N) (r : ℝ) :=
  energy X + r • slopes U X

def profileRate (U : Config N) (X Y : Section N) (R : Fin 2 → Section N) (r : ℝ)
    (x : Vertex N) :=
  power U X Y x + (slopes U X x + r*(power U (plus U 0 X) (R 0) x +
    power U (plus U 1 X) (R 1) x))

theorem profile_nn (U : Config N) (X : Section N) (hr : 0 ≤ r) :
    0 ≤ profile U X r x := add_nonneg (sq_nonneg _) (mul_nonneg hr (slopes_nn ..))

theorem profile_slope (U : Config N) (X : Section N) (hr : 0 ≤ r) :
    r * ‖plus U i X x‖^2 ≤ profile U X r x :=
  (mul_le_mul_of_nonneg_left (slope_le i x U X) hr).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem profile_deriv (h : HeatAt V P Y s t)
    (hd : ∀ i, HeatAt V (fun u => plus (V u) i (P u)) (R i) s t) (a : ℝ) :
    HasDerivWithinAt (fun u => profile (V u) (P u) (u-a) x)
      (profileRate (V t) (P t) Y R (t-a) x) s t := by
  have hg : HasDerivWithinAt (fun u : ℝ => u-a) 1 s t :=
    ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt
  have hh := (h.energy_rate x).add (hg.mul (((hd 0).energy_rate x).add ((hd 1).energy_rate x)))
  rw [one_mul] at hh
  exact hh

theorem power_le (U : Config N) (X Y : Section N) :
    power U X Y x ≤ SpatialHeat.laplace N (energy X) x + ‖X x‖^2 + ‖Y x‖^2 := by
  have hh := dissipation x U X Y
  linarith only [hh,slopes_nn x U X,real_inner_le_norm (Y x) (X x),
    sq_nonneg (‖X x‖-‖Y x‖)]

theorem profile_peak (hr : 0 ≤ r) (hm : ∀ y, profile U X r y ≤ profile U X r x)
    (R : Fin 2 → Section N) (Y : Section N) :
    profileRate U X Y R r x ≤ 2*‖Y x‖*‖X x‖ +
      r*(‖plus U 0 X x‖^2 + ‖R 0 x‖^2) + r*(‖plus U 1 X x‖^2 + ‖R 1 x‖^2) := by
  have hp := scalar_at_peak x hm
  rw [profile,slopes,map_add,map_smul,map_add,Pi.add_apply,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul] at hp
  have h₀ := mul_le_mul_of_nonneg_left (power_le x U (plus U 0 X) (R 0)) hr
  have h₁ := mul_le_mul_of_nonneg_left (power_le x U (plus U 1 X) (R 1)) hr
  unfold profileRate
  linarith only [hp,h₀,h₁,dissipation x U X Y,real_inner_le_norm (Y x) (X x)]

end KS.WilsonHeat
