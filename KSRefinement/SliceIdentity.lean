import KSRefinement.SliceExponent

/-!
# Exact tilted Gaussian integrand on the sharp physical region

The tree weight can be any positive continuous function. No invariance
under gauge restoration is used in this identity.
-/
noncomputable section
namespace KS.Flat
open Cube Wilson Grid Torus Decay Real Set
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {b c δ ε ω ℓ z W D t : ℝ}
  {R : Radii k} {d : MorseParameters} {B : Bond N T → SU2}
  {x y : Source N T k → ℝ} {f : (Source N T k → ℝ) → ℝ}
  {V : (Fine N T k → SU2) → ℝ} {v : ℕ → Shell.Row (Source N T k) → ℝ}

namespace SliceBounds

theorem density_eq (h : SliceBounds R d δ ε ω ℓ)
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c) (hb : 2*b ≤ ε^2)
    (hu : d.Valid N T k (coarseField B) δ f x) (hV : ∀ u, 0 < V u) (ht : 0 < t)
    (hy : y ∈ R.region B b ω) :
    R.density B V b t (f x) (R.normalization N T t) y =
      ENNReal.ofReal (morseDensity f x t.toNNReal y) *
      ENNReal.ofReal (exp (-(R.residual B d f x V t y))) := by
  letI := fineMetric N T k
  have hh := R.valid.localChart (h.output hc) hB
  have hm := (hu.2.coordinates (d := d)).determinant _ (h.inside hc hB hu hb hy).le
  have hz := ((R.selected_iff (h.output hc) hB).mp hy.1).1
  rw [h.transfer hc hB hu hb hy] at hz
  have hw := hh.chart.weight_pos hh.bound.gap hh.gap (hz.le.trans R.valid.size.outer)
  have hj := R.valid.size.box.array_pos hz
  have ht' := (Real.toNNReal_pos.mpr ht).ne'
  have hs := R.valid.size.box.scale_pos
  have ha : 0 < (linkScale R.d ^ Fintype.card (Bond N T))⁻¹ := by positivity
  have he := slice_exponent ha (prefactor_pos (Target N T) ht')
    (prefactor_pos (Source N T k) ht') hw hj
    (hV (linksAt (freeReference k B) (hardSolve N T k (coarseField B) d.r y)))
    hm (f y) (f x) (normalEnergy (baseMatrix N T k (coarseField B)) y) t
  have hy' := hy.1
  unfold Radii.selected at hy'
  rw [Radii.density,selectedDensity,indicator_of_mem hy']
  let u := hardSolve N T k (coarseField B) R.r y
  change _ * (ENNReal.ofReal (gaussianPrefactor (Target N T) t.toNNReal *
      exp (-normalEnergy (baseMatrix N T k (coarseField B)) y / (t.toNNReal:ℝ)) *
      hardWeight N T k (coarseField B) u) *
      ENNReal.ofReal (innerCut R.d u * (arrayJac R.d u * V (linksAt (freeReference k B) u)))) = _
  unfold u
  rw [h.bump hc hB hb hy,one_mul,h.transfer hc hB hu hb hy,morseDensity,Real.coe_toNNReal _ ht.le]
  exact he

theorem represents_of_residual (h : SliceBounds R d δ ε ω (2*d.inverse*Shell.radius z t))
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c) (hb : 2*b = ε^2)
    (hu : d.Valid N T k (coarseField B) δ f x) (hx : CentralMargin k B d x ε)
    (hV : Continuous V) (hp : ∀ u, 0 < V u) (ht : 0 < t) (hz : 0 < z)
    (hw : (Fintype.card (Source N T k) : ℝ) ≤ W)
    (hd : Shell.radius z t ≤ d.image) (hr : R.C*z ≤ ω)
    (hv : Shell.Perturbation v 5 9 (Fintype.card (Source N T k) * D) D)
    (heq : ∀ y ∈ R.region B b ω,
      Shell.potential v 5 t.toNNReal (centeredMorse f x y) = R.residual B d f x V t y) :
    Shell.Represents z D W t
      (exp (f x/t-R.normalization N T t) * (outputValue k R.r R.d c t.toNNReal
        ((retainedFree N T k b).indicator V) B).toReal) (Shell.loopCoeffs v) := by
  apply h.represents hc hB hb hu hx hV ht hz hw hd hr hv
  intro y hy
  rw [Shell.weight,one_mul,heq y hy]
  exact h.density_eq hc hB hb.le hu hp ht hy

end SliceBounds
end KS.Flat
