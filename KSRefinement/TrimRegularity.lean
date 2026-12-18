import KSRefinement.TrimSolution

/-!
# Smoothness of each global coefficient of the exact residual
-/
noncomputable section
namespace KS.Flat
open Cube Block Trial Decay Torus Wilson Real Iteration
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
local instance : Fintype (Degree 5) := Fintype.ofFinite _

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {δ ε ω ℓ u c μ : ℝ} {B : Bond N T → SU2} {d : MorseParameters} {R : Radii k}
  {f : (Source N T k → ℝ) → ℝ} {x y w : Source N T k → ℝ}

namespace TrimBounds
variable (h : TrimBounds R d δ ε ω ℓ u)
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c)
    (hv : d.Valid N T k (coarseField B) δ f x)
include h

theorem domain : 2*d.inverse*u < d.domain := by
  rw [mul_comm]
  exact (lt_div_iff₀ (mul_pos zero_lt_two d.inverse_pos)).mp h.room

include hv

theorem eval_size (hw : ‖w‖ < u) : ‖fromMorse d f x w-x‖ < 2*d.inverse*u := by
  let := fineMetric N T k
  rw [fromMorse,add_sub_cancel_left]
  exact (hv.2.inverse_size d.window (hw.trans h.room)).trans_lt
    (mul_lt_mul_of_pos_left hw (mul_pos zero_lt_two d.inverse_pos))

theorem eval_smooth (hw : ‖w‖ < u) (n : ℕ) : ContDiffAt ℝ n (fromMorse d f x) w := by
  let := fineMetric N T k
  have hh := hv.2.solve d.window (hw.trans h.room)
  have he := (hv.2.inverse_derivative d.window hh.1).2 n
  rw [hh.2.1] at he
  exact contDiffAt_const.add he

include hc hB

theorem jacobian_smooth (hy : ‖y-x‖ < 2*d.inverse*u) (n : ℕ) :
    ContDiffAt ℝ n (R.jacobianCost B d f x) y := by
  let := fineMetric N T k
  have hz := (h.free_size hv hy.le).trans_le (min_le_left ..)
  have hs := (h.derivative hc hB hv hy).2 n
  have hh := R.valid.localChart (h.toSliceBounds.output hc) hB
  have hg := hh.chart.weight_pos hh.bound.gap hh.gap (hz.le.trans R.valid.size.outer)
  have hl := (hh.chart.weight_smooth (hz.le.trans R.valid.size.outer) n).log hg.ne'
  have ha := (arrayJac_smooth R.d n).contDiffAt.log (R.valid.size.box.array_pos hz).ne'
  have hm := (hv.2.log_smooth d.window (hy.trans h.domain).le n).comp y
    (contDiffAt_id.sub (contDiffAt_const (c := x)))
  exact (hm.sub (hl.comp y hs)).sub (ha.comp y hs)

theorem inherited_smooth (hm : 0 < μ) (v : Jets) (j : ℕ)
    (hy : ‖y-x‖ < 2*d.inverse*u) (n : ℕ) :
    ContDiffAt ℝ n (inherited k B d μ v j) y := by
  have hz := (h.free_size hv hy.le).trans_le (min_le_right ..)
  have hs := (h.derivative hc hB hv hy).2 n
  obtain ⟨_,_,hd⟩ := local_derivatives hm n
  have hb (e : Degree 5) : ‖loopJet v (j+1) e‖ ≤ ‖v‖ :=
    (loopJet_bound _ _ _).trans (norm_le_pi_norm _ _)
  exact (hd N T k (coarseField B) hb (t := 1) (by simp) _ hz).1.comp y hs

theorem local_smooth (hm : 0 < μ) (v : Jets) (j : ℕ) (hy : ‖y-x‖ < 2*d.inverse*u) (n : ℕ) :
    ContDiffAt ℝ n (R.localTilt B d f x μ v j) y := by
  apply ContDiffAt.add _ (h.inherited_smooth hc hB hv hm v j hy n)
  by_cases he : j = 0
  · simp only [ite_eq_left he]
    exact h.jacobian_smooth hc hB hv hy n
  simp only [ite_eq_right he]
  exact contDiffAt_const

theorem global_smooth (hm : 0 < μ) (v : Jets) (j n : ℕ) :
    ContDiff ℝ n (R.globalTilt B d u f x μ v j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  have ht := trimBox_strict h.positive a
  exact (h.local_smooth hc hB hv hm v j (h.eval_size hv ht) n).comp a
    ((h.eval_smooth hv ht n).comp a (trimBox_smooth _ _).contDiffAt)

end TrimBounds
end KS.Flat
