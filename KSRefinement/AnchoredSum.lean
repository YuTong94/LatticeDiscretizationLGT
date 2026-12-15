import KSRefinement.AnchoredDerivative

/-!
# Summing the interpolated estimates over roots

The elementary decay split reserves one factor for the summation over
roots and keeps one factor in the separation of the two chosen indices.
-/
noncomputable section
namespace KS.Flat
open Finset Real
open scoped Classical

variable {I J Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [PseudoMetricSpace Z]
  {p : I → Z} {q : J → Z} {n l : ℕ} {θ A B G : ℝ}
  {F : J → (I → ℝ) → ℝ}

def sumRate (l : ℕ) (θ : ℝ) := 2*(θ/2^l)/6

theorem sumRate_pos (l : ℕ) (hθ : 0 < θ) : 0 < sumRate l θ := by
  unfold sumRate
  positivity

/-- The first derivative is the only hypothesis here that asks for spatial decay. -/
structure RootControlAt (p : I → Z) (z : Z) (θ A B : ℝ) (l : ℕ)
    (f : (I → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ (↑(l+1:ℕ)) f
  bounded : EntryBound B (l+1) f
  first : ∀ i x, |Shell.partialD i f x| ≤ A * exp (-θ * dist (p i) z)

theorem RootControlAt.two {z : Z} {f : (I → ℝ) → ℝ}
    (h : RootControlAt p z θ A B l f) (hθ : 0 ≤ θ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : n ≤ l) (w : Fin n → I) (a b : Fin n) (x) :
    |coordinateValue f w x| ≤ (A+B)*3^l * exp (-sumRate l θ * dist (p (w a)) (p (w b))) *
      exp (-sumRate l θ * dist (p (w a)) z) := by
  have he := (Anchored.first (d := fun i => dist (p i) z) h.first).all
    hθ hA (fun _ => dist_nonneg) h.smooth hB h.bounded hn
  have hc (i) := he w i x
  unfold sumRate
  apply split_decay (by positivity) (by positivity) (dist_triangle_right ..)
  · rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hc a
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hc b

theorem pair_of_roots (hθ : 0 ≤ θ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : GrowthAt q (sumRate l θ) G) (h : ∀ j, RootControlAt p (q j) θ A B l (F j)) :
    PairBound p (sumRate l θ) ((A+B)*3^l*G) l (fun x => ∑ j, F j x) := by
  intro n hn w a b x
  have hd (j) (_ : j ∈ univ) : ContDiff ℝ n (F j) :=
    (h j).smooth.of_le (by exact_mod_cast hn.trans (Nat.le_succ l))
  rw [coordinateValue,iteratedFDeriv_sum hd,sum_apply,ContinuousMultilinearMap.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ =>
    (h j).two hθ hA hB hn w a b x).trans ?_)
  rw [← mul_sum,mul_right_comm _ G]
  exact mul_le_mul_of_nonneg_left (hg _) (by positivity)

end KS.Flat
