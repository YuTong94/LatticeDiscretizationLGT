import KSRefinement.InheritedSensitivity

/-!
# First derivative of a single Haar logarithm after reconstruction
-/
noncomputable section
namespace KS
open Axial Grid Trial Block Wilson Cube Flat Decay Real Metric
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

namespace Cube
variable {I : Type} [Fintype I] {a d : ℝ}

def pickColor (i : I) : (I × Fin 3 → ℝ) →L[ℝ] Color :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i,j)

theorem pick_le (i : I) (x : I × Fin 3 → ℝ) : ‖pickColor i x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm x (i,j)

def logHaar (d : ℝ) (v : Color) := -log (haarJac d v)

theorem LinkBox.log_derivative (h : LinkBox d) (ha : a < d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Color, ‖y‖ ≤ a → ‖fderiv ℝ (logHaar d) y‖ ≤ M := by
  have hc : ContinuousOn (fderiv ℝ (logHaar d)) (closedBall 0 a) := by
    intro x hx
    exact ((h.log_smooth ((mem_closedBall_zero_iff.mp hx).trans_lt ha) 1).fderiv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  exact ⟨|C|,abs_nonneg _,fun y hy =>
    (hC y (mem_closedBall_zero_iff.mpr hy)).trans (le_abs_self _)⟩

end Cube

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k N T : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} (Q : ShellChart A k)

theorem haar_eq (m : ℕ) (a : Fine N T k) :
    Q.term m U 0 (.inr (.inl a)) = logHaar Q.R.d ∘ pickColor a ∘ Q.free m U := rfl

theorem haar_zero (m : ℕ) (a : Fine N T k) {j : ℕ} (hj : j ≠ 0) :
    Q.term m U j (.inr (.inl a)) = fun _ => 0 := by
  funext w
  simp only [term,Radii.globalTerm,Function.comp_apply,Radii.localTerm,Sum.elim_inr,
    Sum.elim_inl,if_neg hj]

theorem haar_first :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j : ℕ, ∀ U : SpaceTime N T,
      Q.near U → ∀ a i w,
        |Shell.partialD i (Q.term m U j (.inr (.inl a))) w| ≤ C *
          exp (-Q.rate*dist (finePos N T k i) (finePos N T k (a,0))) := by
  obtain ⟨C,hc,h⟩ := Q.R.valid.size.box.log_derivative (Q.P.cap_inside.trans_le (min_le_left ..))
  obtain ⟨D,hd,hd'⟩ := Q.uniform_free
  refine ⟨C*D,mul_nonneg hc hd.le,?_⟩
  intro N T _ _ m j U hu a i w
  by_cases hj : j = 0
  · subst j
    have hv := (pick_le a _).trans (Q.cap_bound hu m w)
    have hz : DifferentiableAt ℝ (logHaar Q.R.d) (pickColor a (Q.free m U w)) :=
      (Q.R.valid.size.box.log_smooth (hv.trans_lt (Q.P.cap_inside.trans_le (min_le_left ..))) 1
        ).differentiableAt (by simp)
    have he := (Q.free_smooth hu m 1).differentiable (by simp) w
    have hb : ‖pickColor a (fderiv ℝ (Q.free m U) w (unit i))‖ ≤
        D*exp (-Q.rate*dist (finePos N T k i) (finePos N T k (a,0))) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
      rw [Real.norm_eq_abs]
      exact jacobian_decay (hd' N T m U hu w).1 (a,l) i
    rw [Q.haar_eq,Shell.partialD,fderiv_comp w hz ((pickColor a).differentiableAt.comp w he),
      fderiv_comp w (pickColor a).differentiableAt he,ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← Real.norm_eq_abs,
      mul_assoc C]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (h _ hv) hb (norm_nonneg _) hc)
  rw [Q.haar_zero m a hj,Shell.partialD,fderiv_const_apply,ContinuousLinearMap.zero_apply,abs_zero]
  positivity

end Tile.ShellChart
end KS
