import KSRefinement.TrimBounds

/-!
# Global extension of the five shell coefficients

First trim the new coordinates, then evaluate the true inverse of the
Morse map. The resulting global polynomial agrees identically with the
residual on the retained image.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Block Trial Decay Torus Wilson Real Finset
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 1024

theorem trimBox_strict {I : Type} [Fintype I] {u : ℝ} (hu : 0 < u) (w : I → ℝ) :
    ‖trimBox u w‖ < u := by
  apply (pi_norm_lt_iff hu).mpr
  intro i
  rw [trimBox,Real.norm_eq_abs]
  by_cases he : u ≤ |w i|
  · rw [trim.outside hu he,abs_zero]
    exact hu
  rw [trim,abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans_lt
    (lt_of_not_ge he)

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}
  {δ ε ω ℓ u b c t : ℝ} {B : Bond N T → SU2} {d : MorseParameters} {R : Radii k}
  {f : (Source N T k → ℝ) → ℝ} {x y : Source N T k → ℝ}

def Radii.globalTilt (R : Radii k) (B : Bond N T → SU2) (d : MorseParameters) (u : ℝ)
    (f : (Source N T k → ℝ) → ℝ) (x : Source N T k → ℝ) (μ : ℝ) (v : Jets) (j : ℕ) :=
  R.localTilt B d f x μ v j ∘ fromMorse d f x ∘ trimBox u

namespace TrimBounds
variable (h : TrimBounds R d δ ε ω ℓ u)
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c) (hb : 2*b ≤ ε^2)
    (hv : d.Valid N T k (coarseField B) δ f x)
include h hc hB hb hv

theorem no_trim (hy : y ∈ R.region B b ω) :
    trimBox u (centeredMorse f x y) = centeredMorse f x y := by
  letI := fineMetric N T k
  have hh := h.toSliceBounds
  have ha := (hh.inside hc hB hv hb hy).trans d.window.inside
  have hr := (hv.2.roots (y-x) ha.le).rows.sup_bound d.rate.le d.root_pos.le (y-x)
  refine trimBox_inside h.positive (hr.trans ((mul_le_mul_of_nonneg_left ?_ d.root_pos.le).trans
    h.inactive))
  exact (norm_sub_le _ _).trans (add_le_add
    (R.outer_bound (hh.output hc) hB h.fine hb hy) hv.1.minimum.size)

theorem on_region (μ : ℝ) (v : Jets) (hy : y ∈ R.region B b ω) (j : ℕ) :
    R.globalTilt B d u f x μ v j (centeredMorse f x y) = R.localTilt B d f x μ v j y := by
  letI := fineMetric N T k
  rw [Radii.globalTilt,Function.comp_apply,Function.comp_apply,h.no_trim hc hB hb hv hy,
    (hv.2.coordinates (d := d)).recover (h.toSliceBounds.inside hc hB hv hb hy).le]

omit hv in
theorem exact (A : Interaction S) (m : ℕ) (ht : 0 < t)
    (hs : ColorInvariant S.μ (A.atRatio m))
    (hf : d.Valid N T k (coarseField B) δ (constrainedEnergy A m 0 (coarseField B) d.r) x)
    (hy : y ∈ R.region B b ω) :
    let F := constrainedEnergy (N := N) (T := T) (k := k) A m 0 (coarseField B) d.r
    Shell.potential (R.globalTilt B d u F x S.μ (A.atRatio m)) 5 t.toNNReal (centeredMorse F x y) =
      R.residual B d F x (trialFree N T k S.μ t (A.atRatio m)) t y := by
  have he := R.classical_polynomial A m B d ht hs x y
  refine Eq.trans ?_ he.symm
  exact sum_congr rfl fun j _ => congrArg (fun a => (t.toNNReal:ℝ)^j * a)
    (h.on_region hc hB hb hf _ _ hy j)

end TrimBounds
end KS.Flat
