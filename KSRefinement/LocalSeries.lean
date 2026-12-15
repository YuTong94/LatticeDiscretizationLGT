import KSRefinement.AtBound
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiating a normally convergent series on an open set

The same summable majorant applies to the functions and their first
n Fréchet derivatives. The domain may be infinite dimensional. No
extension of the functions beyond the open set is required.
-/
noncomputable section
namespace KS.Smooth.AtBound
open Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {A : ℝ} {x : E} {g : E → F}

theorem derivative (h : AtBound (n+1) g x A) :
    AtBound n (fderiv ℝ g) x A := by
  refine ⟨h.nonneg,h.smooth.fderiv_right (by simp),fun j hj => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.estimate _ (Nat.succ_le_succ hj)

theorem of_derivative {s : Set E} (hs : IsOpen s) (hx : x ∈ s)
    (hd : ∀ y ∈ s, DifferentiableAt ℝ g y)
    (hv : ‖g x‖ ≤ A) (he : ∀ y ∈ s, AtBound n (fderiv ℝ g) y A) :
    AtBound (n+1) g x A := by
  have hf : ContDiffOn ℝ (↑n + 1) g s :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hs).mpr
      ⟨fun y hy => (hd y hy).differentiableWithinAt,by simp,
        fun y hy => (he y hy).smooth.contDiffWithinAt⟩
  refine ⟨(he x hx).nonneg,by simpa using hf.contDiffAt (hs.mem_nhds hx),?_⟩
  rintro (_|j) hj
  · simpa only [norm_iteratedFDeriv_zero] using hv
  rw [← norm_iteratedFDeriv_fderiv]
  exact (he x hx).estimate _ (Nat.le_of_succ_le_succ hj)

omit [NormedSpace ℝ F] in
private theorem tsum_bound {ι : Type} {u : ι → ℝ} {f : ι → F}
    (hu : Summable u) (h : ∀ i, ‖f i‖ ≤ u i) : ‖∑' i, f i‖ ≤ ∑' i, u i := by
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) h hu
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hu)

theorem series {ι : Type} [CompleteSpace F] {s : Set E} (hs : IsOpen s) (hc : IsPreconnected s)
    {f : ι → E → F} {u : ι → ℝ} (hu : Summable u)
    (hf : ∀ i y, y ∈ s → AtBound n (f i) y (u i)) (hx : x ∈ s) :
    AtBound n (fun y => ∑' i, f i y) x (∑' i, u i) := by
  induction n generalizing F x with
  | zero =>
    have hb (i y) (hy : y ∈ s) := (hf i y hy).value
    have hd := continuousOn_tsum (fun i y hy =>
      (hf i y hy).smooth.continuousAt.continuousWithinAt) hu hb
    refine zero (contDiffOn_zero.mpr hd |>.contDiffAt (hs.mem_nhds hx)) ?_
    exact tsum_bound hu (fun i => hb i x hx)
  | succ n ih =>
    have hb (i y) (hy : y ∈ s) := (hf i y hy).value
    have hm (y) (hy : y ∈ s) : Summable (fun i => f i y) :=
      Summable.of_norm_bounded u hu (fun i => hb i y hy)
    have hd (y) (hy : y ∈ s) : HasFDerivAt (fun z => ∑' i, f i z)
        (∑' i, fderiv ℝ (f i) y) y :=
      hasFDerivAt_tsum_of_isPreconnected (f' := fun i => fderiv ℝ (f i)) hu hs hc
        (fun i z hz => ((hf i z hz).smooth.differentiableAt (by simp)).hasFDerivAt)
        (fun i z hz => (hf i z hz).derivative.value) hx (hm x hx) hy
    refine of_derivative hs hx (fun y hy => (hd y hy).differentiableAt) ?_ ?_
    · exact tsum_bound hu (fun i => hb i x hx)
    intro y hy
    apply (ih (F := E →L[ℝ] F) (f := fun i => fderiv ℝ (f i))
      (fun i z hz => (hf i z hz).derivative) hy).congr
    filter_upwards [hs.mem_nhds hy] with z hz
    exact (hd z hz).fderiv

theorem telescope [CompleteSpace F] {s : Set E} (hs : IsOpen s) (hc : IsPreconnected s)
    {f : ℕ → E → F} {u : ℕ → ℝ} (hu : Summable u)
    (hf : ∀ i y, y ∈ s → AtBound n (fun z => f (i+1) z - f i z) y (u i))
    (hg : ∀ y ∈ s, Tendsto (fun i => f i y) atTop (𝓝 (g y))) (hx : x ∈ s) :
    AtBound n (fun y => g y - f 0 y) x (∑' i, u i) := by
  apply (series hs hc (f := fun i z => f (i+1) z - f i z) hu hf hx).congr
  filter_upwards [hs.mem_nhds hx] with y hy
  have hm : Summable fun i => ‖f (i+1) y - f i y‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (hf i y hy).value) hu
  symm
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_summable_norm hm]
  simp_rw [Finset.sum_range_sub (fun i => f i y)]
  exact (hg y hy).sub_const _

end KS.Smooth.AtBound
