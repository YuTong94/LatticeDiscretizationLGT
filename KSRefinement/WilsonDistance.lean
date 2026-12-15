import KSRefinement.WilsonVelocity

/-!
# Unitary comparison of two moving links

Differentiating their relative transport removes the term proportional
to the distance of the links. This yields a polynomial slope bound.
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
variable {p q : ℝ → SU2} {v w : ℝ → Quat}

theorem relative_unit (p q : SU2) :
    ‖star (p : Quat) * (q : Quat) - 1‖ = ‖(q : Quat) - p‖ := by
  have hp : star (p:Quat)*(p:Quat) = 1 := p.property.1
  rw [← hp,← mul_sub,norm_mul,norm_star,Block.norm_unit,one_mul]

theorem relative_deriv {P Q : Quat} (hp : Moves p P r s t) (hq : Moves q Q r s t)
    (hP : star P = -P) :
    HasDerivWithinAt (fun u => star (p u : Quat) * (q u : Quat))
      (r • (star (p t : Quat)*(Q-P)*(q t : Quat))) s t := by
  unfold Moves at hp hq
  have hd := (star_deriv hp).mul hq
  rw [Quaternion.star_smul,star_mul,hP,mul_neg,smul_neg,neg_mul,smul_mul_assoc,
    mul_smul_comm,← mul_assoc,neg_add_eq_sub,← smul_sub,← sub_mul,← mul_sub] at hd
  exact hd

theorem link_distance (hab : a ≤ b) (hr : 0 ≤ r)
    (hp : ∀ t ∈ Icc a b, Moves p (v t) r (Icc a b) t)
    (hq : ∀ t ∈ Icc a b, Moves q (w t) r (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, star (v t) = -(v t)) (h : ∀ t ∈ Icc a b, ‖w t-v t‖ ≤ W) :
    ‖(q b : Quat) - p b‖ ≤ ‖(q a : Quat) - p a‖ + (r*W)*(b-a) := by
  let f := fun u => star (p u : Quat) * (q u : Quat)
  let d := fun u => r • (star (p u : Quat)*(w u-v u)*(q u : Quat))
  have hd : ∀ u ∈ Icc a b, HasDerivWithinAt f (d u) (Icc a b) u :=
    fun u hu => relative_deriv (hp u hu) (hq u hu) (hv u hu)
  have hb : ∀ u ∈ Ico a b, ‖d u‖ ≤ r*W := by
    intro u hu
    dsimp only [d]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,
      norm_mul,norm_mul,norm_star,Block.norm_unit,Block.norm_unit,mul_one,one_mul]
    exact mul_le_mul_of_nonneg_left (h u ⟨hu.1,hu.2.le⟩) hr
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hb b (right_mem_Icc.mpr hab)
  rw [← relative_unit,← relative_unit (p a),add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub (f b) (f a) 1).trans (add_le_add he le_rfl)

theorem link_displacement (hab : a ≤ b) (hr : 0 ≤ r)
    (hq : ∀ t ∈ Icc a b, Moves q (w t) r (Icc a b) t)
    (h : ∀ t ∈ Icc a b, ‖w t‖ ≤ W) :
    ‖(q b : Quat) - q a‖ ≤ (r*W)*(b-a) := by
  have hp (t) (_ : t ∈ Icc a b) : Moves (fun _ => q a) 0 r (Icc a b) t := by
    unfold Moves
    rw [zero_mul,smul_zero]
    exact (hasDerivAt_const ..).hasDerivWithinAt
  simpa only [sub_self,norm_zero,zero_add] using link_distance (v := fun _ => 0) hab hr
    hp hq (fun _ _ => by simp) (fun u hu => by rw [sub_zero]; exact h u hu)

end KS.WilsonHeat
