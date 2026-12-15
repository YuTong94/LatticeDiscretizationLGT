import KSRefinement.HessianLipschitz
import KSRefinement.TrialTensorRows

/-!
# Uniform weighted Hessian and gradient estimates in the free variables
-/
noncomputable section
namespace KS.Flat
open Decay Block Metric Axial
open scoped Matrix Classical

variable {S : Schedule}

theorem free_rows (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B m,
      ∀ {t : ℝ}, |t| ≤ 1 → ∀ x y : Source N T k → ℝ, ‖x‖ < 1/3 → ‖y‖ < 1/3 →
        let f := (freeEnergy A m t B : (Source N T k → ℝ) → ℝ)
        let p := finePos N T k
        ExpRows p p (S.μ/12) C (hessian f x) ∧
        ExpRows p p (S.μ/12) (L*‖y-x‖) (hessian f y - hessian f x) := by
  have hm := S.positive
  obtain ⟨C,hc,h2⟩ := free_decay A hA k 2
  obtain ⟨L,hl,h3⟩ := free_decay A hA k 3
  obtain ⟨G,hg,hp⟩ := fine_growth k (show 0 < S.μ/12 by positivity)
  have he : S.μ/6 = 2*(S.μ/12) := by ring
  rw [he] at h2 h3
  refine ⟨C*G,L*G,by positivity,by positivity,?_⟩
  intro N T _ _ B m t ht x y hx hy
  refine ⟨(h2 N T B m ht x hx).hessian_rows hc (hp N T),?_⟩
  exact hessian_change (convex_ball (0 : Source N T k → ℝ) (1/3))
    (fun _ h => freeEnergy_smooth A hA m 3 ht B (mem_ball_zero_iff.mp h)) hl
    (fun v h => h3 N T B m ht v (mem_ball_zero_iff.mp h)) (hp N T)
    (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy)

theorem free_grad_lipschitz (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B m,
      ∀ {t : ℝ}, |t| ≤ 1 → ∀ x y : Source N T k → ℝ, ‖x‖ < 1/3 → ‖y‖ < 1/3 →
        let f := (freeEnergy A m t B : (Source N T k → ℝ) → ℝ)
        ‖gradVec f y - gradVec f x‖ ≤ C*‖y-x‖ := by
  obtain ⟨C,hc,h2⟩ := free_decay A hA k 2
  refine ⟨C,hc,?_⟩
  intro N T _ _ B m t ht x y hx hy
  exact grad_change (convex_ball (0 : Source N T k → ℝ) (1/3))
    (fun _ h => freeEnergy_smooth A hA m 2 ht B (mem_ball_zero_iff.mp h)) hc
    (fun v h => h2 N T B m ht v (mem_ball_zero_iff.mp h))
    (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy)

end KS.Flat
