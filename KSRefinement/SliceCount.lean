import KSRefinement.TiltRows

/-!
# Volume factors in the extended tilt

The right inverse embeds the output coordinates into the fine free
coordinates. The root sum estimates are therefore linear in the number
of integration coordinates, with a constant depending on the stride.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Block Trial Decay Torus Wilson Real Finset Grid
open scoped Classical Matrix

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {r g η C : ℝ}

theorem card_of_section {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {L : Matrix J I ℝ} {R : Matrix I J ℝ} (h : L*R = 1) :
    Fintype.card J ≤ Fintype.card I := by
  have hi : Function.Injective (Matrix.toLin' R) := by
    intro x y he
    change R *ᵥ x = R *ᵥ y at he
    have hf := congrArg (fun v => L *ᵥ v) he
    simpa only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec] using hf
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem HardChart.target_card (h : HardChart N T k B r g η C) :
    (Fintype.card (Target N T) : ℝ) ≤ Fintype.card (Source N T k) :=
  Nat.cast_le.mpr (card_of_section h.chart.right)

theorem free_card (N T k : ℕ) [NeZero N] [NeZero T] :
    (Fintype.card (Fine N T k) : ℝ) ≤ Fintype.card (Source N T k) := by
  change _ ≤ (Fintype.card (Fine N T k × Fin 3) : ℝ)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by norm_num)

theorem HardChart.site_card (h : HardChart N T k B r g η C) :
    sites N T k ≤ Fintype.card (Source N T k) * ((2:ℝ)^k)^3 := by
  have he : (Fintype.card (Target N T) : ℝ) = 9 * (T:ℝ) * N * N := by
    change (Fintype.card ((Point N T × Fin 3) × Fin 3) : ℝ) = _
    rw [Fintype.card_prod,Fintype.card_prod,count,Fintype.card_fin]
    push_cast
    ring
  have ht := h.target_card
  rw [he] at ht
  have ha : (T:ℝ) * N * N ≤ Fintype.card (Source N T k) :=
    (show (T:ℝ) * N * N ≤ 9*T*N*N by
      nlinarith [show 0 ≤ (T:ℝ)*N*N by positivity]).trans ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [sites,count]
  push_cast
  exact le_of_eq (by ring)

theorem inherited_bound {S : Schedule} (A : Interaction S) (hA : A.Regular) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ m j, ∀ B : Links,
      ∀ x : Source N T k → ℝ, ‖x‖ < 1/3 →
      |rootedTotal N T k S.μ 1 (loopJet (A.atRatio m) j) (background N T k B x)| ≤ sites N T k * D := by
  obtain ⟨M,hm,hv⟩ := A.initial hA
  obtain ⟨D,hd,h⟩ := local_derivatives S.positive 0
  refine ⟨M*D,mul_nonneg hm.le hd,?_⟩
  intro N T k _ _ m j B x hx
  have hj (e) := (loopJet_bound (A.atRatio m) j e).trans (hv m e)
  have he := (h N T k B hj (t := 1) (by simp) x hx).2 0 le_rfl
  simpa only [norm_iteratedFDeriv_zero,Function.comp_apply,Real.norm_eq_abs] using he

end KS.Flat
