import KSRefinement.TiltRootSum

/-!
# A first-derivative locality criterion for the concrete perturbation

The bound on higher coordinate derivatives of each term in the trace
sum is unweighted and need only run through order eleven.
-/
noncomputable section
namespace KS

theorem Flat.PairBound.const_add {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
    {p : I → Z} {θ C : ℝ} {l : ℕ} {f : (I → ℝ) → ℝ} (h : Flat.PairBound p θ C l f)
    (a : ℝ) : Flat.PairBound p θ C l (fun x => a+f x) := by
  intro n hn w i j x
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have he := h _ hn w i j x
    simp only [Flat.coordinateValue,iteratedFDeriv_succ_apply_right,fderiv_const_add] at he ⊢
    exact he

namespace Tile.ShellChart
open Flat Trial Axial Block Grid Finset
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k N T : ℕ} [NeZero N] [NeZero T]
  {θ C D : ℝ} {U : SpaceTime N T} {m : ℕ} (Q : ShellChart A k)

def term (m : ℕ) (U : SpaceTime N T) :=
  Q.R.globalTerm (readB U) Q.d Q.P.u (Q.energy m U) (Q.center m U) S.μ (A.atRatio m)

def rootBounds (m : ℕ) (U : SpaceTime N T) (θ C D : ℝ) :=
  ∀ j ∈ range 5, ∀ a, RootControlAt (finePos N T k) (tiltPos N T k a) θ C D 10 (Q.term m U j a)

theorem tilt_eq (hu : Axial.Regular Q.P.σ (lift U)) (j : ℕ) :
    Q.tilt m U j = fun w => (if j = 0 then gramCost k (readB U) else 0) +
      ∑ a, Q.term m U j a w := by
  have hf := Q.center_valid m Q.P.small.le Q.P.top.tolerance hu
  have hb : Axial.Regular Q.R.σ (coarseField (readB U)) := by
    rw [readB,coarseField,(Torus.chart N T).pack_read]
    exact hu.weaken Q.P.top.regular
  exact funext fun _ => Q.P.top.global_sum hf (Q.R.valid.chart _ _ _ hb) _ _ j _

theorem pairs_of_roots (hθ : 0 < θ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : Axial.Regular Q.P.σ (lift U)) (hh : Q.rootBounds m U θ C D)
    {G : ℝ} (hg : GrowthAt (tiltPos N T k) (sumRate 10 θ) G) :
    Q.pairs m U (sumRate 10 θ) ((C+D)*3^10*G) := by
  intro j hj
  rw [Q.tilt_eq hu j]
  exact (pair_of_roots hθ.le hC hD hg (hh j hj)).const_add _

theorem uniform_of_roots (hA : A.Regular) (hθ : 0 < θ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ s M : ℝ, 0 < s ∧ 0 ≤ M ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m : ℕ, ∀ U : SpaceTime N T,
      Axial.Regular s (lift U) → Q.rootBounds m U θ C D → Q.bounded m U M := by
  obtain ⟨G,hG,hg⟩ := tilt_growth k (sumRate_pos 10 hθ)
  obtain ⟨s,M,hs,hM,hm⟩ := Q.uniform_of_pairs hA (sumRate_pos 10 hθ)
    (by positivity : 0 ≤ (C+D)*3^10*G)
  refine ⟨min s Q.P.σ,M,lt_min hs Q.P.small,hM,?_⟩
  intro N T _ _ m U hu hh
  exact hm N T m U (hu.weaken (min_le_left ..))
    (Q.pairs_of_roots hθ hC hD (hu.weaken (min_le_right ..)) hh (hg N T))

end Tile.ShellChart
end KS
