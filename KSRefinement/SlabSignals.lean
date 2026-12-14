import KSRefinement.ChannelPower
import KSRefinement.SurfaceBox

/-!
# Absolute superposition of the minimizing curves

The output links may be any bounded function on the universal cover.
Neither decay nor periodicity of the input is used.
-/

noncomputable section
namespace KS.SlabTime
open Real
open Cover (Site Edge Field step)
open Fiber (Dir)
open Block (scaledCurl)

variable {N : ℕ} {c : ℝ} {A : Field}

def signal (N : ℕ) (c : ℝ) (A : Field) : Signals :=
  fun x i => ∑' b, A b • channel N c b x i

theorem weight_sum (hc : 0 < c) (N : ℕ) (x : Site) :
    Summable (fun b => weight N c b x) :=
  (Cover.centered_mass (exponent_pos hc) (Cover.cell N x)).summable

theorem signal_sum (hc : Short c) (hN : 0 < N) (ha : Slab.boundedField A)
    (x : Site) (i : Dir) :
    HasSum (fun b => A b • channel N c b x i) (signal N c A x i) := by
  obtain ⟨M,hM,h⟩ := ha
  refine Summable.hasSum ?_
  refine Summable.of_norm_bounded _ (((weight_sum hc.1 N x).mul_left (curveCost c)).mul_left M)
    (fun b => ?_)
  change ‖A b • channel N c b x i‖ ≤ _
  refine (norm_smul (A b) (channel N c b x i)).le.trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_mul (h b) (channel_bound hc hN b x i) (norm_nonneg _) hM

theorem face_sum (hc : 0 < c) (hN : 0 < N) (ha : Slab.boundedField A)
    (x : Site) (i j : Dir) :
    HasSum (fun b => A b * face N c b x i j)
      (scaledCurl N (Slab.extend N c A) i j x) := by
  refine ((Slab.derivative_sum hc hN ha (x,j) i).sub
    (Slab.derivative_sum hc hN ha (x,i) j)).congr_fun fun b => ?_
  rw [face,mul_comm,sub_mul]

theorem signal_time (hc : Short c) (hN : 0 < N) (ha : Slab.boundedField A)
    (x : Site) (i : Dir) (hi : i ≠ 0) :
    mean (signal N c A x i) = scaledCurl N (Slab.extend N c A) 0 i x := by
  let M := (ContinuousMap.evalCLM ℝ (1:Time)).comp J
  have h := (signal_sum hc hN ha x i).map M M.continuous
  refine HasSum.unique h ((face_sum hc.1 hN ha x 0 i).congr_fun (fun b => ?_))
  rw [Function.comp_apply,map_smul,smul_eq_mul]
  have hb := (point_feasible hc hN b).2 x
  rcases (show ∀ i : Dir, i ≠ 0 → i = 1 ∨ i = 2 by decide) i hi with rfl|rfl
  · exact congrArg (A b * ·) hb.1
  exact congrArg (A b * ·) hb.2

theorem signal_evolves (hc : Short c) (hN : 0 < N) (ha : Slab.boundedField A)
    (x : Site) :
    evolves (signal N c A) x (scaledCurl N (Slab.extend N c A) 1 2 x) := by
  have h₁ := (signal_sum hc hN ha (step x 1) 2).sub (signal_sum hc hN ha x 2)
  have h₂ := (signal_sum hc hN ha (step x 2) 1).sub (signal_sum hc hN ha x 1)
  have h₃ := ((h₁.sub h₂).map J J.continuous)
  have h₄ := (face_sum hc.1 hN ha x 1 2).smul_const (constant 1)
  have he (a : ℝ) : a • constant 1 = constant a := by
    ext t
    simp
  rw [he] at h₄
  refine HasSum.unique (signal_sum hc hN ha x 0) ((h₄.add h₃).congr_fun fun b => ?_)
  rw [Function.comp_apply,mul_smul,he,← smul_sub,← smul_sub,← smul_sub,map_smul,← smul_add]
  rfl

theorem face_price (hc : Short c) (hN : 0 < N) (ha : Slab.boundedField A)
    (x : Site) (i : Dir) :
    scaledCurl N (Slab.extend N c A) (first i) (second i) x ^ 2 ≤
      18 * price c * nearby c (signal N c A) x := by
  fin_cases i
  · exact spatial_price hc.1 (signal_evolves hc hN ha x)
  · have h := temporal_price hc.1 (signal N c A) x 1
    rw [signal_time hc hN ha x _ (by decide)] at h
    exact h
  have h := temporal_price hc.1 (signal N c A) x 2
  rw [signal_time hc hN ha x _ (by decide)] at h
  exact h

end KS.SlabTime
