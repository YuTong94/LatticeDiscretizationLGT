import KSRefinement.HardChart

/-!
# Equation (5) on the periodic lattice

The iteration and uniqueness apply to the original group equation.
The estimate uses the actual plaquette bound, which can be much
smaller than the uniform input radius.
-/
noncomputable section
namespace KS.Flat
open Axial Decay Filter Topology
open Grid (Repeats)
open scoped Matrix Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {δ d r g η C : ℝ}
  {y : Source N T k → ℝ}

structure HardSolution (B : Links) (r C δ : ℝ) (y : Source N T k → ℝ) : Prop where
  inside : ‖hardSolve N T k B r y‖ < r
  exact : Binary.raw^[k] (background N T k B (hardSolve N T k B r y)) = B
  kernel : hardKernel N T k B *ᵥ hardSolve N T k B r y = hardKernel N T k B *ᵥ y
  unique : ∀ z : Source N T k → ℝ, ‖z‖ ≤ r →
    Binary.raw^[k] (background N T k B z) = B →
    hardKernel N T k B *ᵥ z = hardKernel N T k B *ᵥ y → z = hardSolve N T k B r y
  size : ‖hardSolve N T k B r y‖ ≤ 2 * C * (‖y‖ + originCost k * δ)
  iteration : Tendsto (fun n : ℕ =>
    (fun x => hardKernel N T k B *ᵥ y -
      hardSection N T k B *ᵥ (hard N T k B x - baseMatrix N T k B *ᵥ x))^[n] 0)
    atTop (𝓝 (hardSolve N T k B r y))

namespace HardChart
variable (h : HardChart N T k B r g η C)
include h

theorem kernelRows :
    ExpRows (finePos N T k) (finePos N T k) η C (hardKernel N T k B) := by
  rw [hardKernel,hardSection,normal_projection]
  exact h.bound.kernel

theorem start (hb : Axial.Regular δ B) (hd : 0 ≤ δ) (y : Source N T k → ℝ) :
    ‖hardKernel N T k B *ᵥ y‖ + ‖hardSection N T k B *ᵥ hard N T k B 0‖ ≤
      C * (‖y‖ + originCost k * δ) := by
  rw [mul_add]
  exact add_le_add (h.kernelRows.norm h.chart.decay.le h.cost.le _)
    ((h.bound.sectionRows.norm h.chart.decay.le h.cost.le _).trans
      (mul_le_mul_of_nonneg_left (hard_origin_bound N T k hb hd) h.cost.le))

theorem margin (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) :
    ‖hardKernel N T k B *ᵥ y‖ + ‖hardSection N T k B *ᵥ hard N T k B 0‖ < r/2 :=
  (h.start hb hd y).trans_lt hs

theorem solution (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) : HardSolution B r C δ y := by
  have ha := h.margin hb hd hs
  obtain ⟨hz,hf,he,hu,ht⟩ := h.chart.solve (y := y) ha
  refine ⟨hz,(h.exact _ hz.le).mp hf,he,fun z hw he' hp =>
    hu z hw ((h.exact _ hw).mpr he') hp,?_,ht⟩
  rw [mul_assoc]
  exact (h.chart.size (y := y) ha).trans (mul_le_mul_of_nonneg_left (h.start hb hd y) zero_le_two)

theorem solution_lipschitz {w : Source N T k → ℝ}
    (hy : HardSolution B r C δ y) (hw : HardSolution B r C δ w) :
    ‖hardSolve N T k B r y - hardSolve N T k B r w‖ ≤ 2*C*‖y-w‖ := by
  have hn := h.chart.lower hy.inside.le hw.inside.le
  have ey := (h.exact _ hy.inside.le).mpr hy.exact
  have ew := (h.exact _ hw.inside.le).mpr hw.exact
  rw [(rectify_iff _ _ h.chart.right _ y).mpr ⟨ey,hy.kernel⟩,
    (rectify_iff _ _ h.chart.right _ w).mpr ⟨ew,hw.kernel⟩,← Matrix.mulVec_sub] at hn
  rw [mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left (h.kernelRows.norm h.chart.decay.le h.cost.le _)
    zero_le_two)

end HardChart

theorem hard_solution (k : ℕ) :
    ∃ d r g η C : ℝ, 0 < d ∧ d ≤ r ∧ 0 < g ∧ 0 < η ∧ η ≤ 1 ∧ 0 < C ∧
      C * (d + originCost k * d) < r/2 ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Repeats N T B →
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ d → Axial.Regular δ B →
          HardChart N T k B r g η C ∧
            ∀ y : Source N T k → ℝ, ‖y‖ ≤ d → HardSolution B r C δ y := by
  obtain ⟨r,g,η,C,hr,hg,hη,hη',hC,ho⟩ := hard_chart k
  have hn := originCost_nonneg k
  let d := min r (r / (4*C*(1+originCost k)))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ r := min_le_left ..
  have hs : C * (d + originCost k * d) < r/2 := by
    have he : d * (4*C*(1+originCost k)) ≤ r :=
      (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    linarith only [he,hr]
  refine ⟨d,r,g,η,C,hd,hd',hg,hη,hη',hC,hs,?_⟩
  intro N T _ _ B hp δ hδ hδ' hb
  have h := ho N T B hp (hb.weaken (hδ'.trans hd'))
  exact ⟨h,fun y hy => h.solution hb hδ
    ((mul_le_mul_of_nonneg_left (add_le_add hy (mul_le_mul_of_nonneg_left hδ' hn)) hC.le).trans_lt hs)⟩

end KS.Flat
