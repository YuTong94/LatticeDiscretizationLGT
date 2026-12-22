import KSRefinement.HighInterpolation

/-!
# From values to derivatives with subexponential costs

For each common depth n the two inputs are indexed by i+kn and j+kn.
The side of the cubic torus is independent of n. Both the scalar
functions and their domains can vary with this side. The constants
in the local derivative interpolation are independent of these choices.
-/
noncomputable section
namespace KS.Block
open Smooth Real
variable {S : Schedule} {p q r R : ℝ} {u v : ℕ → ℝ}

theorem Schedule.rate_eq (S : Schedule) (p : ℝ) (n : ℕ) :
    ((S.s:ℝ)^(-p))^n = exp (-p*(log S.s*n)) := by
  rw [← S.logRate_exp,Schedule.logRate,neg_mul,neg_mul p,mul_assoc]

theorem cubic_comparison (S : Schedule) (k : ℕ) (hq : 0 < q) (hl : q < p)
    (hr : 0 < R) (hu : Subexponential u)
    {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (f : ∀ i, ℕ → E i → ℝ)
    (hv : ∀ i j l n x, ‖x‖ < R →
      ‖f i (j+S.k*n) x - f i (l+S.k*n) x‖ ≤ u i * ((S.s:ℝ)^(-p))^n)
    (hb : ∀ m : ℕ, ∃ r : ℝ, 0 < r ∧ ∃ v : ℕ → ℝ, Subexponential v ∧
      ∀ i j x, ‖x‖ < r → AtBound m (f i j) x (v i)) :
    ∃ s : ℝ, 0 < s ∧ ∃ w : ℕ → ℝ, Subexponential w ∧ ∀ i j l n x, ‖x‖ < s →
      ‖iteratedFDeriv ℝ k (f i (j+S.k*n)) x - iteratedFDeriv ℝ k (f i (l+S.k*n)) x‖ ≤
        w i * ((S.s:ℝ)^(-q))^n := by
  obtain ⟨m,hm,hM⟩ := higher_rate k hq hl
  obtain ⟨r,hr',v,hw,hf⟩ := hb m
  let b := min R r
  have hpos : 0 < b := lt_min hr hr'
  obtain ⟨C,hc,hC⟩ := hM (half_lt_self hpos)
  have hc₀ := zero_le_one.trans hc
  let w (i : ℕ) := max (u i) (v i+v i)
  have hW : Subexponential w := hu.max (hw.add hw)
  refine ⟨b/2,half_pos hpos,_,(Subexponential.const hc₀).mul hW,?_⟩
  intro i j l n x hx
  let f₁ := f i (j+S.k*n)
  let f₂ := f i (l+S.k*n)
  have h₁ (y : E i) (hy : ‖y‖ < b) : AtBound m f₁ y (v i) :=
    hf i _ _ (hy.trans_le (min_le_right ..))
  have h₂ (y : E i) (hy : ‖y‖ < b) : AtBound m f₂ y (v i) :=
    hf i _ _ (hy.trans_le (min_le_right ..))
  have hn : 0 ≤ log S.s * n := mul_nonneg (log_pos S.large).le (Nat.cast_nonneg _)
  have h := hC (E i) (hW.nonneg i) hn (fun y => f₁ y - f₂ y)
    (fun y hy => ((h₁ y hy).sub (h₂ y hy)).mono (le_max_right ..))
    (fun y hy => by
      rw [← S.rate_eq]
      exact (hv i j l n y (hy.trans_le (min_le_left ..))).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))) x hx
  have hx' := hx.trans (half_lt_self hpos)
  have he := fun_iteratedFDeriv_add_apply h.smooth ((h₂ x hx').lower hm).smooth
  simp only [sub_add_cancel] at he
  change ‖iteratedFDeriv ℝ k f₁ x - iteratedFDeriv ℝ k f₂ x‖ ≤ C * w i * _
  rw [he,add_sub_cancel_right,S.rate_eq]
  exact h.estimate _ le_rfl
end KS.Block
