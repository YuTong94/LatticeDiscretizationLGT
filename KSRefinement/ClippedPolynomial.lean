import KSRefinement.ClippedDraw
import KSRefinement.RegularShell

/-!
# Sharpening the draw for the full shell polynomial

The existing row estimates bound variation of the slope in w.
Only the first derivatives at w = 0 still involve the background.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Reconstruction
open scoped NNReal Classical
variable {X A J K : Type} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype J] [DecidableEq J] [Fintype K] {t : ℝ≥0} {c D d r R ε L H : ℝ}
    {V W : Row J → ℝ} {M : Measure X} {g : Row J → X}
    {s : Set (Row J)} {b : Set (Row K)}

variable {v : ℕ → Row J → ℝ} {n k : ℕ} {C : ℝ}

theorem Rows.op_bound (h : Rows (n+1) V D) (x : Row J) : ‖fderiv ℝ V x‖ ≤ D := by
  obtain ⟨B,hB,hb⟩ := h.2.2
  apply ContinuousLinearMap.opNorm_le_bound _ h.nonneg
  intro y
  rw [Real.norm_eq_abs,basis_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hB (norm_nonneg y))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul ((hb i).bound x) (norm_le_pi_norm y i) (abs_nonneg _) (hb i).nonneg

theorem Rows.change (h : Rows (n+1) V D) (x y : Row J) :
    |V x - V y| ≤ D * ‖x-y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.1 x) (fun x _ => h.op_bound x) (mem_univ y) (mem_univ x)

theorem Perturbation.slope_change (h : Perturbation v k (n+1) C D) (ht : (t:ℝ) ≤ 1)
    (x y : Row J) (i : J) :
    |partialD i (potential v k t) x - partialD i (potential v k t) y| ≤ k*D*‖x-y‖ := by
  rw [h.partial_eq,potential,potential,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => D*‖x-y‖) ?_).trans_eq
  · simp [mul_assoc]
  intro j hj
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^j)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ t.val_nonneg ht)).trans
    ((h.deriv j hj i).change x y)

theorem Perturbation.slope_small (h : Perturbation v k (n+1) C D) (ht : (t:ℝ) ≤ 1)
    (h₀ : ∀ i, |partialD i (potential v k t) 0| ≤ H*d) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (w : Row J) (i : J) :
    |partialD i (potential v k t) w| ≤ (H+k*D)*(d+‖w‖) := by
  have hh := h.slope_change ht w 0 i
  rw [sub_zero] at hh
  have hD := h.row
  linarith only [abs_sub_abs_le_abs_sub (partialD i (potential v k t) w)
    (partialD i (potential v k t) 0),hh,h₀ i,
    mul_nonneg hH (norm_nonneg w),mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hD) hd]

theorem uniform_draw (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ τ →
      ∀ (J : Type) [Fintype J] [DecidableEq J] (v : ℕ → Row J → ℝ) (C : ℝ),
      Perturbation v 5 9 C D → ∀ (X K : Type) [MeasurableSpace X] [Fintype K],
      ∀ M : Measure X, ∀ s b (g : Row J → X),
      Overlap M t (potential v 5 t) s (b : Set (Row K)) g →
      box J (radius c t) ⊆ s → box K c ⊆ b →
      ∀ d H : ℝ, 0 ≤ d → 0 ≤ H → (∀ i, |partialD i (potential v 5 t) 0| ≤ H*d) →
      0 < M.real univ ∧ ∃ F : Row J → Row J, Measurable F ∧
        Comparison.tv (cond M univ) ((normals J).map (g ∘ F)) ≤ clipFee J c t ∧
        (∀ z, ‖F z - √(t:ℝ) • z‖ ≤ (H+5*D)*(d + radius c t)*t) ∧
        ∀ z ∈ box J (cutoff c t), F z ∈ box J (radius c t) ∧ F z ∈ s := by
  have hp : 0 ≤ ((5:ℕ):ℝ)*D := by positivity
  obtain ⟨τ,hτ,hτ',hsmall⟩ := small_variance hc hp
  refine ⟨τ,hτ,fun t ht ht' J _ _ v C h X K _ _ M s b g ho hi hj d H hd hH h₀ => ?_⟩
  have ht₁ := ht'.trans hτ'
  obtain ⟨hs,hx⟩ := hsmall t (by exact_mod_cast (pos_of_ne_zero ht)) ht'
  obtain ⟨hm,hv,hg⟩ := h.admissible.smooth t ht ht₁
  apply ho.shrinking_draw hm hv hg hi hj ht ht₁ hc hp hx hs _ (by positivity) hd
  intro w _ i
  simpa using! h.slope_small ht₁ h₀ hd hH w i

end KS.Shell
