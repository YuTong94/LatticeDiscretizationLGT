import KSRefinement.PolarMatrix

/-!
# Weighted absolute row bounds by testing one field

The sign test works in finite volume even for stencils folded across
the period. A separate estimate for a fixed finite stencil permits
arbitrary growth of the majorant away from the origin.
-/
noncomputable section
namespace KS.Stencil.Form
open Flat Finset
open scoped Classical

variable {I : Type} {f : (I → ℝ) → ℝ}

theorem fixed_weight (h : Form I f) (w : I → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (v : I → ℝ) (L : ℝ), 0 ≤ L →
      (∀ j, |v j| ≤ L * w j) → |f v| ≤ L * D := by
  induction h with
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ => by simp⟩
  | read i =>
    exact ⟨|w i|,abs_nonneg _,fun _ _ hl hv =>
      (hv i).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hl)⟩
  | @add f g _ _ a b =>
    obtain ⟨C,hc,ha⟩ := a
    obtain ⟨D,hd,hb⟩ := b
    refine ⟨C+D,add_nonneg hc hd,fun v L hl hv => ?_⟩
    rw [mul_add]
    exact (abs_add_le _ _).trans (add_le_add (ha v L hl hv) (hb v L hl hv))
  | @mul c f _ a =>
    obtain ⟨D,hd,ha⟩ := a
    refine ⟨|c| * D,by positivity,fun v L hl hv => ?_⟩
    rw [abs_mul,mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (ha v L hl hv) (abs_nonneg _)

variable [Fintype I] [DecidableEq I]

theorem of_linear (L : (I → ℝ) →ₗ[ℝ] ℝ) : Form I L := by
  let u (i : I) (x : I → ℝ) := L (Flat.unit i) * x i
  have h : (fun x => ∑ i, u i x) = L := by
    funext x
    have he : ∑ i, x i • Flat.unit i = x := by
      funext i
      simp [Flat.unit,Pi.single_apply]
    calc
      _ = L (∑ i, x i • Flat.unit i) := by
        simp only [u,map_sum,map_smul,smul_eq_mul,mul_comm]
      _ = L x := congrArg _ he
  exact h ▸ Form.sum (u := u) univ (fun i => (Form.read i).mul _)

theorem test (h : Form I f) {w : I → ℝ} {D : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ v : I → ℝ, (∀ j, |v j| ≤ w j) → |f v| ≤ D) :
    ∑ i, w i * |f (Flat.unit i)| ≤ D := by
  let v (i : I) := if 0 ≤ f (Flat.unit i) then w i else -w i
  have hv (i : I) : |v i| ≤ w i := by
    unfold v
    split <;> simp [abs_of_nonneg (hw i)]
  apply le_trans _ (ht v hv)
  apply le_trans _ (le_abs_self _)
  rw [← Flat.expansion h v]
  apply sum_le_sum
  intro i _
  unfold v
  split
  · rename_i hi
    rw [abs_of_nonneg hi]
  rename_i hi
  rw [abs_of_neg (lt_of_not_ge hi),neg_mul,mul_neg]

end KS.Stencil.Form
