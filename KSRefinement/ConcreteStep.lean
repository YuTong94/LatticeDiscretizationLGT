import KSRefinement.ShellChart

/-!
# Reduction of a grouped step to estimates on explicit functions

All radii, energies, coefficients and the normalization of the
physical integral are supplied by the chart. The only choice left to
the localization estimate is the array of field-independent constants.
-/
noncomputable section
namespace KS.Tile
open Flat Trial Block Grid
open scoped Classical

set_option synthInstance.maxSize 1024

variable {N T i j m : ℕ} [NeZero N] [NeZero T] {S : Schedule} {A : Interaction S}
    {Q : ShellChart A (i-j)} {ρ b c z D H : ℝ} {U : States N T j}

theorem ShellChart.step_shell (Q : ShellChart A (i-j)) (hj : j ≤ i)
    (hr : 0 < ρ) (hc : 0 < c) (hb : 0 < b) (hz : 0 < z)
    (ha : Q.P.Fits N i j ρ b c z) (hs : ColorInvariant S.μ (A.atRatio m))
    (hu : U ∈ support _ _ (width N j c))
    (hx : Q.margin m U (chordScale N i b)) (hv : Q.bounded m U D) :
    Shell.Represents z D (9 * volume (N*2^i) (T*2^i)) (localCoupling N ρ i)
      (sliceMass N T S.μ ρ hj Q.R b c (A.atRatio m)
        (Q.R.normalization (N*2^j) (T*2^j) (localCoupling N ρ i)) (Q.minimum m) U)
      (Q.coeffs m U) := by
  have hd := chordScale_pos N j hc
  have he := (chordScale_sq N j hc).le
  have hi := chordScale_sq N i hb
  have hf := Q.center_valid m hd.le ha.1.tolerance (Cube.belongs hd he hu)
  refine slice_represents hj S.positive hr ha.1.toSliceBounds he hu hi hf rfl hx hz ha.2.1 ha.2.2 hv ?_
  intro y hy
  exact ha.1.exact he (readB_mem hu) hi.le A m (localCoupling_pos hr N i) hs hf hy

def StepEstimates (N T i j m : ℕ) [NeZero N] [NeZero T] (Q : ShellChart A (i-j))
    (ρ b c D H : ℝ) : Prop :=
  ∃ a : Point (N*2^j) (T*2^j) → ℕ → ℝ, ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
    Q.margin m U (chordScale N i b) ∧ Q.bounded m U D ∧
    Localized S.μ (localCoupling N ρ j) H (A.atRatio (m+(i-j))) U
      (Shell.rescaleEnergy (localCoupling N ρ i) (localCoupling N ρ j)
        (Q.minimum m U) (Q.coeffs m U)) a

theorem StepEstimates.expansion (h : StepEstimates N T i j m Q ρ b c D H)
    (hj : j ≤ i) (hr : 0 < ρ) (hc : 0 < c) (hb : 0 < b) (hz : 0 < z)
    (ha : Q.P.Fits N i j ρ b c z) (hs : ColorInvariant S.μ (A.atRatio m)) :
    Nonempty (FiberExpansion N T hj Q.R m S.μ ρ A.atRatio b c z D 9 H) := by
  obtain ⟨a,h⟩ := h
  refine ⟨⟨Q.R.normalization (N*2^j) (T*2^j) (localCoupling N ρ i),
    Q.minimum m,Q.coeffs m,a,?_,fun U hu => (h U hu).2.2⟩⟩
  intro U hu
  exact Q.step_shell hj hr hc hb hz ha hs hu (h U hu).1 (h U hu).2.1

end KS.Tile
