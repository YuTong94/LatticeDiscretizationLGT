import KSRefinement.TrialFiber

/-!
# The two remaining grouped-step estimates for the exact fiber integral

The normalization and the minimum may be chosen by the expansion.
Their cancellation in the event identity is independent of regularity.
-/
noncomputable section
namespace KS
open Trial Trial.Segment Block MeasureTheory
open scoped NNReal ENNReal Classical

set_option synthInstance.maxSize 1024

structure Flat.Radii (k : ℕ) where
  r : ℝ
  d : ℝ
  a : ℝ
  σ : ℝ
  g : ℝ
  η : ℝ
  C : ℝ
  valid : Flat.BlockRadius k r d a σ g η C

def Flat.radii (k : ℕ) : Flat.Radii k := Classical.choice (by
  obtain ⟨r,d,a,σ,g,η,C,h⟩ := Flat.block_radius k
  exact ⟨⟨r,d,a,σ,g,η,C,h⟩⟩)

namespace Tile
variable {N T i j m : ℕ} [NeZero N] [NeZero T] {μ ρ b c z D V H : ℝ}
  {v : ℕ → Jets} {hj : j ≤ i} {R : Flat.Radii (i-j)}

def sliceMass (N T : ℕ) [NeZero N] [NeZero T] (μ ρ : ℝ) {i j : ℕ} (hj : j ≤ i)
    (R : Flat.Radii (i-j)) (b c : ℝ) (w : Jets) (L : ℝ) (E : States N T j → ℝ)
    (U : States N T j) :=
  Real.exp (E U / localCoupling N ρ i - L) *
    fiberReal N T μ ρ hj R.r R.d (width N i b) (width N j c)
      (localCoupling N ρ i).toNNReal w U

theorem factorized_sliceMass (hj : j ≤ i) (R : Flat.Radii (i-j)) (b c : ℝ) (w : Jets)
    (L : ℝ) (E : States N T j → ℝ) :
    factorized (support _ _ (width N j c)) L (localCoupling N ρ i) E
      (sliceMass N T μ ρ hj R b c w L E) =
    fiberReal N T μ ρ hj R.r R.d (width N i b) (width N j c)
      (localCoupling N ρ i).toNNReal w := by
  ext U
  by_cases hu : U ∈ support _ _ (width N j c)
  · rw [factorized,Set.indicator_of_mem hu,sliceMass,← mul_assoc,← Real.exp_add,
      sub_add_sub_cancel,sub_self,Real.exp_zero,one_mul]
  rw [factorized,Set.indicator_of_not_mem hu,fiberReal,fiber_off ρ hj w hu,ENNReal.toReal_zero]

structure FiberExpansion (N T : ℕ) [NeZero N] [NeZero T] {i j : ℕ} (hj : j ≤ i)
    (R : Flat.Radii (i-j)) (m : ℕ) (μ ρ : ℝ) (v : ℕ → Jets) (b c z D V H : ℝ) where
  L : ℝ
  minimum : States N T j → ℝ
  coeffs : States N T j → ℕ → ℝ
  constant : Grid.Point (N*2^j) (T*2^j) → ℕ → ℝ
  shell : ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
    Shell.Represents z D (V * volume (N*2^i) (T*2^i)) (localCoupling N ρ i)
      (sliceMass N T μ ρ hj R b c (v m) L minimum U) (coeffs U)
  rooted : ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
    Localized μ (localCoupling N ρ j) H (v (m+(i-j))) U
      (Shell.rescaleEnergy (localCoupling N ρ i) (localCoupling N ρ j)
        (minimum U) (coeffs U)) constant

def FiberExpansion.step (h : FiberExpansion N T hj R m μ ρ v b c z D V H)
    (hm : 0 < μ) (hr : 0 < ρ)
    (hb : 2*width N i b ≤ R.σ^2) (hc : 2*width N j c ≤ R.σ^2) :
    StepData N T i j m μ ρ v b c z D V H := by
  have ht := (Real.toNNReal_pos.mpr (localCoupling_pos hr N i)).ne'
  have hp := fiber_real N T hm ρ hj R.valid hb hc ht (v m)
  refine ⟨h.L,h.minimum,sliceMass N T μ ρ hj R b c (v m) h.L h.minimum,
    h.coeffs,h.constant,?_,?_,h.shell,h.rooted⟩
  · rw [factorized_sliceMass]
    exact hp.1.aestronglyMeasurable
  rw [factorized_sliceMass]
  exact hp.2.event

end Tile
end KS
