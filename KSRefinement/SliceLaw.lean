import KSRefinement.SliceInterior
import KSRefinement.MorseShell

/-!
# The normalized sharp fiber as a law on free links

The scalar removed from the trial integral consists of the chosen energy
and a field-independent normalization. The readout sends the extended
coordinates back to physical free links.
-/
noncomputable section
namespace KS.Flat
open Cube Wilson Grid Torus Decay MeasureTheory Metric Set Real
open scoped Classical Matrix ENNReal NNReal

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {b c δ ε ω ℓ z W D L E t : ℝ}
  {R : Radii k} {d : MorseParameters} {B : Bond N T → SU2}
  {x : Source N T k → ℝ} {f : (Source N T k → ℝ) → ℝ}
  {V : (Fine N T k → SU2) → ℝ} {v : ℕ → Shell.Row (Source N T k) → ℝ}

namespace Radii
variable (R : Radii k)

def readout (B : Bond N T → SU2) :=
  fiberRead (freeReference k B) (baseMatrix N T k (coarseField B))
    (hard N T k (coarseField B)) R.r R.d

def density (B : Bond N T → SU2) (V : (Fine N T k → SU2) → ℝ) (b t E L : ℝ) :=
  selectedDensity (freeReference k B) (baseMatrix N T k (coarseField B))
    (hard N T k (coarseField B)) R.r R.d t.toNNReal (retainedFree N T k b) V
    (ENNReal.ofReal (exp (E/t-L)) * ENNReal.ofReal (linkScale R.d ^ Fintype.card (Bond N T))⁻¹)

theorem density_zero {y : Source N T k → ℝ} (hy : y ∉ R.selected B b) :
    R.density B V b t E L y = 0 := by
  unfold selected at hy
  rw [density,selectedDensity,indicator_of_not_mem hy]

variable (hc : 2*c ≤ R.σ^2) (hB : B ∈ retainedOutput N T c)
include hc hB

theorem density_split (hV : Continuous V) :
    SplitLaw (normalProject k B) t.toNNReal (R.density B V b t E L) (R.readout B) :=
  selected_split (R.valid.localChart hc hB).chart R.valid.size.outer _
    (open_free N T k b).measurableSet hV _ _

theorem density_mass :
    (readLaw (R.density B V b t E L) (R.readout B)).real univ =
      exp (E/t-L) * (outputValue k R.r R.d c t.toNNReal
        ((retainedFree N T k b).indicator V) B).toReal := by
  rw [outputValue,indicator_of_mem hB,Measure.real,density,readout,
    selected_mass (R.valid.localChart hc hB).chart R.valid.size.outer _ _ _ _ _
      ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le]
  rfl

end Radii

theorem SliceBounds.represents (h : SliceBounds R d δ ε ω (2*d.inverse*Shell.radius z t))
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c) (hb : 2*b = ε^2)
    (hu : d.Valid N T k (coarseField B) δ f x) (hx : CentralMargin k B d x ε)
    (hV : Continuous V) (ht : 0 < t) (hz : 0 < z)
    (hw : (Fintype.card (Source N T k) : ℝ) ≤ W)
    (hd : Shell.radius z t ≤ d.image) (hr : R.C*z ≤ ω)
    (hv : Shell.Perturbation v 5 9 (Fintype.card (Source N T k) * D) D)
    (heq : ∀ y ∈ R.region B b ω, R.density B V b t (f x) L y =
      ENNReal.ofReal (morseDensity f x t.toNNReal y) *
      ENNReal.ofReal (Shell.weight (Shell.potential v 5 t.toNNReal) 1 (centeredMorse f x y))) :
    Shell.Represents z D W t
      (exp (f x/t-L) * (outputValue k R.r R.d c t.toNNReal
        ((retainedFree N T k b).indicator V) B).toReal) (Shell.loopCoeffs v) := by
  letI := fineMetric N T k
  have hh := R.valid.localChart (h.output hc) hB
  have hp : Rows R.η R.C (normalProject k B) := hh.bound.projection
  rw [← R.density_mass (h.output hc) hB]
  exact hu.2.represents (d := d) ht hz (R.density_split (h.output hc) hB hV)
    hp hh.chart.decay.le hh.cost.le hw hd (R.measurable_region (h.output hc) hB b ω)
    (fun _ => h.inside hc hB hu hb.le) inter_subset_right
    (fun _ hy hn => R.density_zero fun hh => hn ⟨hh,hy⟩)
    hr (h.inner hc hB hu hb hx) hv heq

end KS.Flat
