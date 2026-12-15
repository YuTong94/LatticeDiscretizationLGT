import KSRefinement.TrimJacobian

/-!
# Exponential rows of the two reconstructed coordinates

The inverse and the hard solution are differentiated at the actual
trimmed point. Both the forward and transposed derivative matrices are
uniform in the Gaussian variable.
-/
noncomputable section
namespace KS.Flat
open Decay Real Cube Torus Wilson
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {δ ε ω ℓ u c C : ℝ} {B : Bond N T → SU2} {d : MorseParameters} {R : Radii k}
  {f : (Source N T k → ℝ) → ℝ} {x y w : Source N T k → ℝ}

def globalInput {I : Type} [Fintype I] [DecidableEq I] (d : MorseParameters) (u : ℝ)
    (f : (I → ℝ) → ℝ) (x : I → ℝ) := fromMorse d f x ∘ trimBox u

def globalFree (k : ℕ) (B : Bond N T → SU2) (d : MorseParameters) (u : ℝ)
    (f : (Source N T k → ℝ) → ℝ) (x : Source N T k → ℝ) :=
  hardSolve N T k (coarseField B) d.r ∘ globalInput d u f x

namespace TrimBounds
variable (h : TrimBounds R d δ ε ω ℓ u)
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c)
    (hv : d.Valid N T k (coarseField B) δ f x)
    (ht : ∀ t, ‖fderiv ℝ (trim u) t 1‖ ≤ C) (hC : 0 < C)
include h hv

theorem inverse_rows (hw : ‖w‖ < u) :
    let p := finePos N T k
    let J := jacobian (fromMorse d f x) w
    ExpRows p p d.ρ (2*d.inverse) J ∧ ExpRows p p d.ρ (2*d.inverse) Jᵀ := by
  letI := fineMetric N T k
  have hs := hv.2.solve d.window (hw.trans h.room)
  have he := (hv.2.inverse_derivative d.window hs.1).1
  rw [hs.2.1] at he
  have hi := (hv.2.inverse_rows d.window hs.1.le).2.2
  have hj := jacobian_derivative (he.const_add x)
  dsimp only
  change jacobian (fromMorse d f x) w = _ at hj
  rw [hj]
  exact hi

theorem input_smooth (n : ℕ) : ContDiff ℝ n (globalInput d u f x) := by
  refine contDiff_iff_contDiffAt.mpr fun a => ?_
  exact (h.eval_smooth hv (trimBox_strict h.positive a) n).comp a
    (trimBox_smooth _ _).contDiffAt

include ht hC in
theorem input_rows (w : Source N T k → ℝ) :
    let p := finePos N T k
    let J := jacobian (globalInput d u f x) w
    ExpRows p p d.ρ (2*d.inverse*C) J ∧ ExpRows p p d.ρ (2*d.inverse*C) Jᵀ := by
  have hw := trimBox_strict h.positive w
  obtain ⟨ha,hb⟩ := h.inverse_rows hv hw
  obtain ⟨hc,hd⟩ := trimBox_rows ht (finePos N T k) d.ρ w
  dsimp only [globalInput]
  rw [jacobian_comp ((h.eval_smooth hv hw 1).differentiableAt (by simp))
    ((trimBox_smooth u 1).differentiable (by simp) w),Matrix.transpose_mul]
  refine ⟨ha.mul hc d.decay.le hC.le,?_⟩
  rw [mul_comm _ C]
  exact hd.mul hb d.decay.le (mul_pos zero_lt_two d.inverse_pos).le

include hc hB

theorem solution_rows (hy : ‖y-x‖ < 2*d.inverse*u) :
    let p := finePos N T k
    let J := jacobian (hardSolve N T k (coarseField B) d.r) y
    ExpRows p p R.η (2*R.C) J ∧ ExpRows p p R.η (2*R.C) Jᵀ := by
  have hh := R.valid.localChart (h.toSliceBounds.output hc) hB
  have hz := ((h.free_size hv hy.le).le.trans (min_le_left ..)).trans R.valid.size.outer
  obtain ⟨_,_,ha,hb⟩ := hh.chart.inverse hz
  dsimp only
  rw [jacobian_derivative (h.derivative hc hB hv hy).1]
  refine ⟨ha.mul hh.kernelRows hh.chart.decay.le hh.cost.le,?_⟩
  have he : (hardKernel N T k (coarseField B))ᵀ = hardKernel N T k (coarseField B) := by
    rw [hardKernel,hardSection,normal_projection,Matrix.transpose_sub,Matrix.transpose_one,
      projection_symm]
  unfold solutionMatrix levelMatrix
  unfold hardKernel at he
  rw [Matrix.transpose_mul,he,mul_comm (2:ℝ)]
  exact hh.kernelRows.mul hb hh.chart.decay.le zero_le_two

theorem free_smooth (n : ℕ) : ContDiff ℝ n (globalFree k B d u f x) := by
  refine contDiff_iff_contDiffAt.mpr fun a => ?_
  have hy := h.eval_size hv (trimBox_strict h.positive a)
  exact ((h.derivative hc hB hv hy).2 n).comp a (h.input_smooth hv n).contDiffAt

include ht hC in
theorem free_rows (w : Source N T k → ℝ) :
    let p := finePos N T k
    let J := jacobian (globalFree k B d u f x) w
    let θ := min R.η d.ρ
    let D := 2*R.C*(2*d.inverse*C)
    ExpRows p p θ D J ∧ ExpRows p p θ D Jᵀ := by
  have hh := R.valid.localChart (h.toSliceBounds.output hc) hB
  have hy : ‖globalInput d u f x w - x‖ < 2*d.inverse*u :=
    h.eval_size hv (trimBox_strict h.positive w)
  obtain ⟨ha,hb⟩ := h.solution_rows hc hB hv hy
  obtain ⟨hi,hj⟩ := h.input_rows hv ht hC w
  have he := (lt_min hh.chart.decay d.decay).le
  dsimp only [globalFree]
  rw [jacobian_comp (((h.derivative hc hB hv hy).2 1).differentiableAt (by simp))
    ((h.input_smooth hv 1).differentiable (by simp) w),Matrix.transpose_mul]
  have hd := d.inverse_pos
  refine ⟨(ha.restrict (min_le_left ..)).mul (hi.restrict (min_le_right ..))
    he (by positivity),?_⟩
  rw [mul_comm (2*R.C)]
  exact (hj.restrict (min_le_right ..)).mul (hb.restrict (min_le_left ..))
    he (mul_pos zero_lt_two hh.cost).le

end TrimBounds
end KS.Flat
