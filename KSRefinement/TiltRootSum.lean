import KSRefinement.TiltRoot

/-!
# Exact rooted decomposition of each coefficient on the extended domain
-/
noncomputable section
namespace KS.Flat
open Axial Grid Block Trial Cube Wilson Torus Real Decay Finset
open scoped Classical Matrix

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {δ ε ℓ u ω : ℝ}
  {R : Radii k} {d : MorseParameters} {B : Bond N T → SU2}
  {f : (Source N T k → ℝ) → ℝ} {x y : Source N T k → ℝ}

theorem jacobian_sum (hv : d.Valid N T k (coarseField B) δ f x)
    (hh : HardChart N T k (coarseField B) R.r R.g R.η R.C) (hy : ‖y-x‖ ≤ d.domain)
    (hz : ‖hardSolve N T k (coarseField B) d.r y‖ < R.d) :
    let z := hardSolve N T k (coarseField B) d.r y
    R.jacobianCost B d f x y =
      gramCost k B + (∑ i, (morseLogEntry f x (y-x) i + correctionEntry k B z i)) +
        ∑ i, -log (haarJac R.d (colors z i)) := by
  let := fineMetric N T k
  let z := hardSolve N T k (coarseField B) d.r y
  have hr := hz.le.trans R.valid.size.outer
  have he : log (rectDet (baseMatrix N T k (coarseField B)) (hardSection N T k (coarseField B))
      (hard N T k (coarseField B)) z) = ∑ i, correctionEntry k B z i :=
    (hh.rect_log hr).log.1.symm
  have ha : log (arrayJac R.d z) = ∑ i, log (haarJac R.d (colors z i)) :=
    Real.log_prod fun i _ => (R.valid.size.box.jac_pos
      ((colors_norm_lt R.valid.size.box.pos).mp hz i)).ne'
  dsimp only [Radii.jacobianCost,gramCost]
  rw [hv.trace_log hy,hh.log_weight hr,he,ha,sum_add_distrib,sum_neg_distrib]
  unfold z
  ring

theorem localTerm_sum (hv : d.Valid N T k (coarseField B) δ f x)
    (hh : HardChart N T k (coarseField B) R.r R.g R.η R.C) (hy : ‖y-x‖ ≤ d.domain)
    (hz : ‖hardSolve N T k (coarseField B) d.r y‖ < R.d)
    (μ : ℝ) (v : Jets) (j : ℕ) :
    R.localTilt B d f x μ v j y =
      (if j = 0 then gramCost k B else 0) + ∑ a, R.localTerm B d f x μ v j a y := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Radii.localTilt]
  by_cases h : j = 0
  · simp only [Radii.localTerm,Sum.elim_inl,Sum.elim_inr,h,ite_true,inherited,rootedTotal]
    rw [jacobian_sum hv hh hy hz]
    abel
  simp only [Radii.localTerm,Sum.elim_inl,Sum.elim_inr,ite_eq_right h,sum_const_zero,zero_add,
    inherited,rootedTotal]

theorem TrimBounds.global_sum (h : TrimBounds R d δ ε ω ℓ u)
    (hv : d.Valid N T k (coarseField B) δ f x)
    (hh : HardChart N T k (coarseField B) R.r R.g R.η R.C)
    (μ : ℝ) (v : Jets) (j : ℕ) (w : Source N T k → ℝ) :
    R.globalTilt B d u f x μ v j w =
      (if j = 0 then gramCost k B else 0) + ∑ a, R.globalTerm B d u f x μ v j a w := by
  have hy := h.eval_size hv (trimBox_strict h.positive w)
  exact localTerm_sum hv hh (hy.trans h.domain).le
    ((h.free_size hv hy.le).trans_le (min_le_left ..)) μ v j

end KS.Flat
