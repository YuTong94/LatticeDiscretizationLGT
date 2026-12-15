import KSRefinement.WilsonSmoothing
import KSRefinement.SpatialSemigroup

/-!
# Short links, their velocities and ordinary first differences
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

def ShortLinks (U : Config N) (A : ℝ) :=
  ∀ x i, ‖(U x i : Quat) - 1‖ ≤ mesh N * A

def LinkSlope (U : Config N) (B : ℝ) :=
  ∀ x i j, ‖(U (x+axis j) i : Quat) - (U x i : Quat)‖ ≤ mesh N ^ 2 * B

omit [NeZero N] in
theorem carry_step (g : SU2) (q : Quat) :
    ‖carry g q - q‖ ≤ 2 * ‖(g : Quat) - 1‖ * ‖q‖ := by
  have he : carry g q - q =
      ((g : Quat)-1)*q*star (g:Quat) + q*star ((g:Quat)-1) := by
    rw [carry,sub_mul,one_mul,sub_mul,star_sub,star_one,mul_sub,mul_one]
    abel
  rw [he]
  refine (norm_add_le ..).trans_eq ?_
  rw [norm_mul,norm_mul,norm_mul,norm_star,norm_star,Block.norm_unit]
  ring

theorem step_size (U : Config N) (X : Section N) :
    up U i X - X = mesh N • plus U i X := by
  rw [mesh,plus_eq,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_smul]

theorem First.difference (h : First U X A B) (hu : ShortLinks U C) (x : Vertex N) (j : Fin 2) :
    ‖X (x+axis j) - X x‖ ≤ mesh N * (B+2*C*A) := by
  have hp := (mesh_pos N).le
  have he : 0 ≤ mesh N * C := (norm_nonneg _).trans (hu x j)
  have h₁ : ‖WilsonHeat.up U j X x - X (x+axis j)‖ ≤ 2*(mesh N*C)*A :=
    (carry_step (U x j) (X (x+axis j))).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hu x j) zero_le_two)
      ((norm_le_pi_norm X (x+axis j)).trans h.size) (norm_nonneg _) (mul_nonneg zero_le_two he))
  have h₂ : ‖WilsonHeat.up U j X x - X x‖ ≤ mesh N*B := by
    refine (norm_le_pi_norm (WilsonHeat.up U j X-X) x).trans ?_
    rw [step_size,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (h.slope j) hp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (WilsonHeat.up U j X x) _).trans ?_
  rw [norm_sub_rev _ (WilsonHeat.up U j X x)]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem wind_skew (U : Config N) : star (wind U i x) = -wind U i x := by
  rw [wind_eq,Pi.smul_apply,Pi.smul_apply,Quaternion.star_smul,Quaternion.star_smul,
    velocity_skew,smul_neg,smul_neg]

theorem Motion.velocity (h : Motion V ((N:ℝ)^2) s t) (x : Vertex N) (i : Fin 2) :
    Moves (fun u => V u x i) (wind (V t) i x) (mesh N) s t := by
  unfold Moves
  rw [wind_eq,Pi.smul_apply,Pi.smul_apply,smul_mul_assoc,smul_mul_assoc,mesh,
    smul_smul (N:ℝ)⁻¹,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_smul]
  exact h.moves x i

theorem Motion.link_deriv (h : Motion V ((N:ℝ)^2) s t) (x : Vertex N) (i : Fin 2) :
    HasDerivWithinAt (fun u => (V u x i : Quat))
      (mesh N • (wind (V t) i x * (V t x i : Quat))) s t := h.velocity x i

end KS.WilsonHeat
