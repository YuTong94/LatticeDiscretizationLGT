import KSRefinement.AliasWeight

/-!
# Fractional moments of the alias majorant

The tent supplies two inverse powers in each coordinate. After taking the
gradient, any additional weight of order strictly below one is still
summable. The bound is independent of the mesh and the real momentum.
-/

noncomputable section
namespace KS.Fiber
open Real Finset

variable {N : ℕ} {γ : ℝ} {θ : Momentum}

/-- One-dimensional tail in a moment of order γ. -/
def seriesTerm (γ : ℝ) (n : ℕ) := (((n:ℝ) + 1) ^ (2 - γ))⁻¹

theorem seriesTerm_pos (γ : ℝ) (n : ℕ) : 0 < seriesTerm γ n := by
  unfold seriesTerm
  positivity

theorem seriesTerm_summable (hγ : γ < 1) : Summable (seriesTerm γ) := by
  have hs := Real.summable_nat_rpow_inv.mpr (show 1 < 2 - γ by linarith)
  simpa only [seriesTerm, Function.comp_def, Nat.cast_add, Nat.cast_one]
    using! hs.comp_injective (i := fun n : ℕ => n + 1) (fun _ _ h => Nat.add_right_cancel h)

def aliasMoment (γ : ℝ) := 2 * ∑' n, seriesTerm γ n

theorem aliasMoment_pos (hγ : γ < 1) : 0 < aliasMoment γ :=
  mul_pos zero_lt_two ((seriesTerm_pos γ 0).trans_le
    ((seriesTerm_summable hγ).le_tsum _ (fun i _ => (seriesTerm_pos γ i).le)))

theorem axis_moment (hγ : γ < 1) (hN : 0 < N) {x : ℝ} (hx : |x| ≤ π) :
    ∑ j : Fin N, ((1+‖wave x j‖)^(2-γ))⁻¹ ≤ aliasMoment γ := by
  have part {f : Fin N → ℕ} (h : Function.Injective f) :
      ∑ j, seriesTerm γ (f j) ≤ ∑' n, seriesTerm γ n := by
    rw [← sum_image (f := seriesTerm γ) h.injOn]
    exact (seriesTerm_summable hγ).sum_le_tsum _ (fun n _ => (seriesTerm_pos γ n).le)
  have twice (j : Fin N) :
      ((1+‖wave x j‖)^(2-γ))⁻¹ ≤ seriesTerm γ j.val + seriesTerm γ (N-j.val) := by
    refine le_trans (b := seriesTerm γ (side j)) ?_ ?_
    · unfold seriesTerm
      apply inv_anti₀ (by positivity)
      exact Real.rpow_le_rpow (by positivity)
        (by linarith only [chord_side hN hx j,Nat.cast_nonneg (α := ℝ) (side j)]) (by linarith)
    unfold side
    rcases le_total j.val (N-j.val) with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (seriesTerm_pos _ _).le
    rw [min_eq_right h]
    exact le_add_of_nonneg_left (seriesTerm_pos _ _).le
  refine (sum_le_sum fun j _ => twice j).trans ?_
  rw [sum_add_distrib,aliasMoment,two_mul]
  refine add_le_add (part Fin.val_injective) (part ?_)
  intro i j h
  change N - i.val = N - j.val at h
  apply Fin.ext
  omega

theorem sum_moment (h₀ : 0 ≤ γ) (hγ : γ < 1) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) :
    ∑ m : Alias N, (bump θ m)^γ * decay θ m ≤ aliasMoment γ ^ 3 := by
  let f := fun i (j : Fin N) => ((1+‖wave (θ i) j‖)^(2-γ))⁻¹
  have he (m : Alias N) : (bump θ m)^γ * decay θ m ≤ ∏ i, f i (m i) := by
    have hp := zero_lt_one.trans_le (envelope_one θ m)
    refine (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (bump_pos θ m).le (bump_le θ m) h₀) (decay_pos _ _).le).trans_eq ?_
    calc
      _ = (envelope θ m ^ (2-γ))⁻¹ := by
        rw [decay,← Real.rpow_two,← Real.rpow_neg hp.le,← Real.rpow_add hp,
          ← Real.rpow_neg hp.le, neg_sub, sub_eq_add_neg]
      _ = _ := by
        unfold envelope
        rw [← Real.finsetProd_rpow _ _ (fun _ _ => by positivity),← prod_inv_distrib]
        rfl
  refine (sum_le_sum fun m _ => he m).trans ?_
  rw [← Fintype.prod_sum f]
  have h := prod_le_prod₀ (s := univ) (f := fun i => ∑ j, f i j) (g := fun _ => aliasMoment γ)
    (fun i _ => sum_nonneg (fun j _ => by unfold f; positivity))
    (fun i _ => axis_moment hγ hN (hθ i))
  simpa only [prod_const,card_univ,Dir,Fintype.card_fin] using h

end KS.Fiber
