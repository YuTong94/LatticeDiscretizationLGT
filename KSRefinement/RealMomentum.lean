import KSRefinement.SlabGauge

/-!
# Uniqueness without choosing fundamental representatives

After grouping aliases the intermediate momentum may lie outside the
original box. A period shift restores the real invertibility statement.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Metric Real

variable {N : ℕ} {c : ℝ}

theorem real_unit_system (hc : 0 < c) (hN : 0 < N) (θ : Momentum) :
    IsUnit (system N c (center θ)) := by
  obtain ⟨η,k,hη,hk⟩ := real_box θ
  rw [hk,(Relabel.translate hN (center η) k).unit_iff c]
  exact system_unit hc hN hη (mem_ball_self (invertibleRadius_pos hc))

theorem real_gram_ne (hN : 0 < N) (θ : Momentum) : (Fiber.gram N θ:ℂ) ≠ 0 := by
  obtain ⟨η,k,hη,hk⟩ := real_box θ
  rw [← gram_real,hk,(Relabel.translate hN (center η) k).gram_eq]
  exact (map_ne_zero _).mpr (gram_ne hN hη (mem_ball_self gramRadius_pos))

theorem projected (hN : 0 < N) (θ : Momentum) (t : ℂ) : P N θ (Mstar N θ t) = 0 := by
  rw [P_apply,coefficient_apply,gram_apply,inv_mul_cancel_left₀ (real_gram_ne hN θ),sub_self]

theorem identified (hc : 0 < c) (hN : 0 < N) {θ : Momentum} {x : Links N} {w : Vector} {t : ℂ}
    (he : Slab.hessian N c θ x + Lstar N θ w = 0)
    (hd : divergence N θ x = Mstar N θ t) :
    lift N c (center θ) (L N θ x) = x := by
  have hu := real_unit_system hc hN θ
  have hh : system N c (center θ) (x,w) = (0,L N θ x) := by
    rw [system_real,saddle_apply,fixed_apply]
    simp only [hd,projected hN,map_zero,add_zero,he]
  rw [lift,response,inverse,← hh,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel _ hu]
  rfl

theorem constraints (hc : 0 < c) (hN : 0 < N) (θ : Momentum) (v : Vector) :
    L N θ (lift N c (center θ) v) = v := by
  have hu := real_unit_system hc hN θ
  have hh : system N c (center θ) (response N c (center θ) v) = (0,v) := by
    rw [response,inverse,← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ hu]; rfl
  rw [system_real,saddle_apply] at hh
  exact congrArg Prod.snd hh

end KS.Strip
