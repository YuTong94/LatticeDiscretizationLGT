import KSRefinement.RootDecay
import KSRefinement.ConstrainedEnergy

/-!
# Spatial bounds for arbitrary derivatives of the full trial action

Two slots may be fixed to coordinate vectors and all the other
directions are arbitrary. The two slots may coincide. This avoids a
volume loss both for the gradient and for a Lipschitz estimate of a
Hessian row. No gauge symmetry is needed.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Block Finset Real Trial Grid Filter Topology Smooth
open scoped Classical

variable {μ D C x y z : ℝ}

theorem split_decay (hm : 0 ≤ μ) (hd : 0 ≤ D)
    (hz : z ≤ x+y) (he : C ≤ D * exp (-(μ/2)*x)) (hf : C ≤ D * exp (-(μ/2)*y)) :
    C ≤ D * exp (-(μ/6)*z) * exp (-(μ/6)*x) := by
  rw [mul_assoc,← exp_add]
  rcases le_total y x with h|h
  · refine he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd)
    nlinarith only [mul_le_mul_of_nonneg_left (hz.trans (add_le_add_left h x)) hm]
  refine hf.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd)
  nlinarith only [mul_le_mul_of_nonneg_left hz hm,mul_le_mul_of_nonneg_left h hm]

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z] {n : ℕ}

/-- Repeated slots and arbitrary remaining directions are allowed. -/
def SlotDecay (p : I → Z) (η B : ℝ) (n : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) :=
  ∀ (m : Fin n → (I → ℝ)) (a b : Fin n) (i j : I), m a = unit i → m b = unit j →
    ‖iteratedFDeriv ℝ n f x m‖ ≤ B * exp (-η * dist (p i) (p j)) * ∏ l, ‖m l‖

theorem trial_decay (hm : 0 < μ) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B : Links,
      ∀ {D : ℝ} {v : Jets}, (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ x, SlotDecay (finePos N T k) (μ/6) (D*C) n
        (rootedTotal N T k μ t v ∘ clipped N T k B) x := by
  obtain ⟨A,ha,hu⟩ := root_decay hm n
  obtain ⟨G,hg,hw⟩ := root_growth k (show 0 < μ/6 by positivity)
  refine ⟨A*G,by positivity,?_⟩
  intro N T _ _ B D v hv t ht x m a b i j hi hj
  let p := finePos N T k
  let q := rootPos N T k
  let f := clippedRoot N T k μ t v B
  let M := ∏ l, ‖m l‖
  have hd := (norm_nonneg _).trans (hv principal)
  have hn : 0 ≤ M := by unfold M; positivity
  have he (z : Point (N*2^k) (T*2^k)) :
      ‖iteratedFDeriv ℝ n (f z) x m‖ ≤
        D*A*M * exp (-(μ/6)*dist (p i) (p j)) * exp (-(μ/6)*dist (p i) (q z)) := by
    have hz := (hu N T k B hv ht z).2 x m
    apply split_decay hm.le (by positivity) (dist_triangle_right ..)
    · rw [mul_right_comm]
      exact hz a i hi
    rw [mul_right_comm]
    exact hz b j hj
  have hs (z) (_ : z ∈ univ) : ContDiff ℝ n (f z) := (hu N T k B hv ht z).1
  change ‖iteratedFDeriv ℝ n (fun y => ∑ z, f z y) x m‖ ≤ _
  rw [iteratedFDeriv_sum hs,sum_apply,ContinuousMultilinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ => he z).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hw N T (p i)) (by positivity :
    0 ≤ D*A*M * exp (-(μ/6)*dist (p i) (p j)))).trans_eq (by unfold M p; ring)

theorem free_decay {S : Schedule} (A : Interaction S) (hA : A.Regular) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B m, ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ x, ‖x‖ < 1/3 → SlotDecay (finePos N T k) (S.μ/6) C n (freeEnergy A m t B) x := by
  obtain ⟨D,hd,hv⟩ := A.initial hA
  obtain ⟨C,hc,hu⟩ := trial_decay S.positive k n
  refine ⟨D*C,by positivity,?_⟩
  intro N T _ _ B m t ht x hx u a b i j hi hj
  have he : freeEnergy A m t B =ᶠ[𝓝 x]
      rootedTotal N T k S.μ t (A.atRatio m) ∘ clipped N T k B := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with y hy
    simp only [freeEnergy,Function.comp_apply,clipped_inside B (x := y) hy]
  rw [iterated_eq he]
  exact hu N T B (hv m) ht x u a b i j hi hj

end KS.Flat
