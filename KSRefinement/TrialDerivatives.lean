import KSRefinement.SmoothPolynomial

/-!
# Uniform derivative estimates in the free variables

This estimate applies at every background, including a nontrivial
coarse connection. The scaled trial action at identity is the special
case B = 1.
-/
noncomputable section
namespace KS.Flat
open Axial Block Cover Trial Finset Smooth Filter Topology
open scoped Classical

variable {N T k n : ℕ} [NeZero N] [NeZero T] {S : Schedule} {μ t : ℝ}

def rootedTotal (N T k : ℕ) [NeZero N] [NeZero T] (μ t : ℝ) (v : Jets) (U : Links) :=
  ∑ z : Grid.Point (N*2^k) (T*2^k), scaledRoot μ t v (Grid.site z) U

theorem rooted_eq (A : Interaction S) (r : ℕ) (x : Source N T k → ℝ) :
    trialEnergy A r t x = rootedTotal N T k S.μ t (A.atRatio r) (background N T k 1 x) := by
  rw [trialEnergy,split_polynomial,lift_state]
  rfl

theorem rooted_derivatives (hm : 0 < μ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B : Links,
      ∀ {D : ℝ} {v : Jets}, (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
        Bound n (rootedTotal N T k μ t v ∘ clipped N T k B) (sites N T k * (D*C)) 1 := by
  obtain ⟨a,ha,hu⟩ := controlled n
  obtain ⟨C,hc,h⟩ := root_derivatives hm n (zero_le_one.trans ha)
  refine ⟨C,hc,?_⟩
  intro N T k _ _ B D v hv t ht
  have he := Bound.sum (univ : Finset (Grid.Point (N*2^k) (T*2^k)))
    (fun z y => scaledRoot μ t v (Grid.site z) (clipped N T k B y))
    (fun _ => D*C) (fun z _ => h (hu N T k B) hv ht (Grid.site z))
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact he

theorem local_derivatives (hm : 0 < μ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B : Links,
      ∀ {D : ℝ} {v : Jets}, (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ x : Source N T k → ℝ, ‖x‖ < 1/3 →
        let F := rootedTotal N T k μ t v ∘ background N T k B
        ContDiffAt ℝ n F x ∧ ∀ i : ℕ, i ≤ n →
          ‖iteratedFDeriv ℝ i F x‖ ≤ sites N T k * (D*C) := by
  obtain ⟨C,hc,h⟩ := rooted_derivatives hm n
  refine ⟨C,hc,?_⟩
  intro N T k _ _ B D v hv t ht x hx
  have he : rootedTotal N T k μ t v ∘ background N T k B =ᶠ[𝓝 x]
      rootedTotal N T k μ t v ∘ clipped N T k B := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with y hy
    simp only [Function.comp_apply,clipped_inside B (x := y) hy]
  have hd := h N T k B hv ht
  refine ⟨hd.smooth.contDiffAt.congr_of_eventuallyEq he,fun i hi => ?_⟩
  rw [iterated_eq he]
  simpa only [one_pow,mul_one] using hd.estimate i hi x

theorem trial_derivatives (A : Interaction S) (hA : A.Regular) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ r : ℕ, ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : Source N T k → ℝ, ‖x‖ < 1/3 →
        ContDiffAt ℝ n (trialEnergy A r t) x ∧ ∀ i : ℕ, i ≤ n →
          ‖iteratedFDeriv ℝ i (trialEnergy A r t) x‖ ≤ sites N T k * C := by
  obtain ⟨D,hd,hv⟩ := A.initial hA
  obtain ⟨C,hc,h⟩ := local_derivatives S.positive n
  refine ⟨D*C,mul_nonneg hd.le hc,?_⟩
  intro N T k _ _ r t ht x hx
  rw [show (trialEnergy A r t : (Source N T k → ℝ) → ℝ) =
    rootedTotal N T k S.μ t (A.atRatio r) ∘ background N T k 1 from funext (rooted_eq A r)]
  exact h N T k 1 (hv r) ht x hx

end KS.Flat
