import KSRefinement.CoareaLogBound

/-!
# A uniform compact subchart for the input Haar logarithms
-/
noncomputable section
namespace KS
open Real Metric Finset
open scoped Classical

namespace Cube
variable {d a : ℝ}

theorem LinkBox.log_bound (h : LinkBox d) (ha : a < d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Color, ‖x‖ ≤ a → |log (haarJac d x)| ≤ D := by
  have hs : ContinuousOn (fun x : Color => log (haarJac d x)) (closedBall 0 a) := by
    intro x hx
    exact (((haarJac_smooth d 0).continuous.continuousAt).log
      (h.jac_pos ((mem_closedBall_zero_iff.mp hx).trans_lt ha)).ne').continuousWithinAt
  obtain ⟨C,hc⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hs
  refine ⟨|C|,abs_nonneg _,fun x hx => ?_⟩
  exact (hc x (mem_closedBall_zero_iff.mpr hx)).trans (le_abs_self C)

theorem LinkBox.array_bound (h : LinkBox d) (ha : a < d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ I : Type, ∀ [Fintype I], ∀ x : I × Fin 3 → ℝ, ‖x‖ ≤ a →
      |log (arrayJac d x)| ≤ Fintype.card I * D := by
  obtain ⟨D,hd,hD⟩ := h.log_bound ha
  refine ⟨D,hd,?_⟩
  intro I _ x hx
  have hi (i : I) : ‖colors x i‖ ≤ a := by
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr fun j => ?_
    exact (norm_le_pi_norm x (i,j)).trans hx
  rw [arrayJac,Real.log_prod _ _ (fun i _ => (h.jac_pos ((hi i).trans_lt ha)).ne')]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hD _ (hi i)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

end Cube

namespace Tile.SliceRadii
open Flat Torus Wilson

variable {N T k : ℕ} [NeZero N] [NeZero T] {R : Radii k} {d : MorseParameters}
  (P : SliceRadii R d) {δ : ℝ} {B : Bond N T → SU2}
  {f : (Source N T k → ℝ) → ℝ} {x y : Source N T k → ℝ}

def cap := 2*d.C*(2*d.inverse*P.u + (d.L + originCost k)*P.σ)

theorem top : TrimBounds R d P.σ P.σ P.ω (P.κ*P.σ) P.u :=
  P.bounds P.small.le le_rfl P.small le_rfl (mul_pos P.factor P.small) le_rfl

theorem cap_inside : P.cap < min R.d (1/3) := P.top.chart

theorem limit (hv : d.Valid N T k (coarseField B) δ f x)
    (hs : δ ≤ P.σ) (hy : ‖y-x‖ ≤ 2*d.inverse*P.u) :
    ‖hardSolve N T k (coarseField B) d.r y‖ ≤ P.cap := by
  have hh := SliceBounds.nearby hv (hy.trans P.top.inner_range)
  refine hh.size.trans (mul_le_mul_of_nonneg_left ?_ (mul_pos zero_lt_two d.bound).le)
  have he := mul_le_mul_of_nonneg_left hs (add_nonneg d.size (originCost_nonneg k))
  linarith [norm_sub_norm_le y x,hv.1.minimum.size]

theorem haar_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ y : Source N T k → ℝ, ‖y‖ ≤ P.cap →
      |log (Cube.arrayJac R.d y)| ≤ Fintype.card (Source N T k) * D := by
  obtain ⟨D,hd,h⟩ := R.valid.size.box.array_bound (P.cap_inside.trans_le (min_le_left ..))
  exact ⟨D,hd,fun N T _ _ y hy => (h _ y hy).trans
    (mul_le_mul_of_nonneg_right (free_card N T k) hd)⟩

end Tile.SliceRadii
end KS
