import KSRefinement.GlobalJacobian

/-!
# Directional decay in the reconstructed links
-/
noncomputable section
namespace KS
open Decay Real Finset Flat
open scoped Classical Matrix

variable {I J Z : Type} [Fintype I] [DecidableEq I]
  [PseudoMetricSpace Z] {p : I → Z} {q : J → Z} {η C : ℝ}

omit [DecidableEq I] in
theorem Decay.ExpRows.decay {M : Matrix J I ℝ} (h : ExpRows q p η C M)
    (j : J) (i : I) : |M j i| ≤ C * exp (-η * dist (p i) (q j)) := by
  rw [dist_comm,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact (single_le_sum (f := fun l => exp (η*dist (q j) (p l))*|M j l|)
    (fun _ _ => mul_nonneg (exp_pos _).le (abs_nonneg _)) (mem_univ i)).trans (h j)

theorem Flat.jacobian_decay {F : (I → ℝ) → J → ℝ} {x : I → ℝ}
    (h : ExpRows q p η C (jacobian F x)) (j : J) (i : I) :
    |fderiv ℝ F x (unit i) j| ≤ C * exp (-η*dist (p i) (q j)) := h.decay j i

theorem Flat.TrimBounds.link_decay {N T k : ℕ} [NeZero N] [NeZero T]
    {δ ε ω ℓ u c : ℝ} {B : Torus.Bond N T → Wilson.SU2} {d : MorseParameters} {R : Radii k}
    {f : (Source N T k → ℝ) → ℝ} {x : Source N T k → ℝ}
    (h : TrimBounds R d δ ε ω ℓ u)
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c)
    (hv : d.Valid N T k (coarseField B) δ f x)
    (ht : ∀ t, ‖fderiv ℝ (trim u) t 1‖ ≤ C) (hC : 0 < C)
    (w : Source N T k → ℝ) (i j : Source N T k) :
    |fderiv ℝ (globalFree k B d u f x) w (unit i) j| ≤
      2*R.C*(2*d.inverse*C) * exp (-(min R.η d.ρ)*dist (finePos N T k i) (finePos N T k j)) :=
  jacobian_decay (h.free_rows hc hB hv ht hC w).1 j i

end KS
