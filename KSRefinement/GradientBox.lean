import KSRefinement.EnergyGradient

/-!
# Uniform regular domain for the gradient and the kernel condition
-/
noncomputable section
namespace KS.Flat
open Axial Block Decay
open scoped Matrix Classical

variable {S : Schedule} {N T k : ℕ} [NeZero N] [NeZero T]
  {r g η C δ d ε : ℝ} {B : Links} {y : Source N T k → ℝ}

structure EnergyRadius (k : ℕ) (r C d ε : ℝ) : Prop where
  pos : 0 < d
  curvature : d ≤ 1/13
  margin : C * (d + originCost k*d) < r/2
  range : 2*C * (d + originCost k*d) < ε

theorem energy_radius (k : ℕ) (hr : 0 < r) (hc : 0 < C) (he : 0 < ε) :
    ∃ d, EnergyRadius k r C d ε := by
  have ho := originCost_nonneg k
  let D := 2*C*(1+originCost k)
  have hp : 0 < D := by unfold D; positivity
  let d := min (1/13) (min r ε / (2*D))
  have hd : 0 < d := by unfold d; positivity
  have hb : 2*C*(d + originCost k*d) < min r ε := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*D)).mp (show d ≤ min r ε / (2*D)
      from min_le_right ..)
    refine lt_of_eq_of_lt (show 2*C*(d + originCost k*d) = d*D by unfold D; ring) ?_
    linarith only [h,mul_pos hd hp]
  exact ⟨d,hd,min_le_left ..,by linarith only [(lt_min_iff.mp hb).1],(lt_min_iff.mp hb).2⟩

theorem EnergyRadius.shrink (h : EnergyRadius k r C d ε) (hc : 0 < C) {a : ℝ}
    (ha : 0 < a) (had : a ≤ d) : EnergyRadius k r C a ε := by
  have hm := add_le_add had (mul_le_mul_of_nonneg_left had (originCost_nonneg k))
  exact ⟨ha,had.trans h.curvature,(mul_le_mul_of_nonneg_left hm hc.le).trans_lt h.margin,
    (mul_le_mul_of_nonneg_left hm (by positivity)).trans_lt h.range⟩

theorem EnergyRadius.inside (h : EnergyRadius k r C d ε) (hc : HardChart N T k B r g η C)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ) (hu : δ ≤ d) (hy : ‖y‖ ≤ d) :
    C * (‖y‖ + originCost k * δ) < r/2 ∧ ‖hardSolve N T k B r y‖ < ε := by
  have hm := add_le_add hy (mul_le_mul_of_nonneg_left hu (originCost_nonneg k))
  have hs := (mul_le_mul_of_nonneg_left hm hc.cost.le).trans_lt h.margin
  exact ⟨hs,(hc.solution hb hd hs).size.trans_lt
    ((mul_le_mul_of_nonneg_left hm (mul_nonneg zero_le_two hc.cost.le)).trans_lt h.range)⟩

theorem uniform_gradient (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ r d M : ℝ, 0 < r ∧ 0 < d ∧ 0 ≤ M ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Grid.Repeats N T B →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ d → Axial.Regular δ B → ∀ m, ∀ {t : ℝ}, |t| ≤ 1 →
        let f := (constrainedEnergy A m t B r : (Source N T k → ℝ) → ℝ)
        ‖gradVec f 0‖ ≤ M*δ ∧
        ∀ y, ‖y‖ ≤ d → (∀ n : ℕ, ContDiffAt ℝ n f y) ∧
          (gradVec f y = 0 → flatProjection (baseMatrix N T k B) *ᵥ y = 0) := by
  obtain ⟨r,g,η,C,hr,_,_,_,hc,ho⟩ := hard_chart k
  obtain ⟨a,ha⟩ := energy_radius k hr hc (show 0 < (1:ℝ)/3 by norm_num)
  let d := min a r
  have hd := lt_min ha.pos hr
  have he := ha.shrink hc hd (min_le_left ..)
  obtain ⟨M,hm,h⟩ := gradient_origin A hA k hc
  refine ⟨r,d,M,hr,hd,hm,?_⟩
  intro N T _ _ B hp δ hδ hu hb m t ht
  have hB := ho N T B hp (hb.weaken (hu.trans (min_le_right ..)))
  have hw : originCost k * δ ≤ d + originCost k * d :=
    (mul_le_mul_of_nonneg_left hu (originCost_nonneg k)).trans (le_add_of_nonneg_left hd.le)
  refine ⟨h N T B m ht hδ (hu.trans he.curvature) hb hB
    ((mul_le_mul_of_nonneg_left hw hc.le).trans_lt he.margin)
    ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_lt he.range),?_⟩
  intro y hy
  obtain ⟨hs,hz⟩ := he.inside hB hb hδ hu hy
  exact ⟨fun n => hB.energy_smooth A hA m n ht hb hδ hs hz,
    hB.critical_kernel A hA m ht hb hδ hs hz⟩

end KS.Flat
