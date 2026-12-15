import KSRefinement.GlobalJacobian

/-!
# The overlap with its physical readout

On the retained set the auxiliary variables drop out and the global
smooth formula recovers the selected free links. Keep this formula
in the measure identity for every measurable event of the links.
-/
noncomputable section
namespace KS.Flat
open Cube Wilson Grid Torus Decay MeasureTheory Metric Set Real
open scoped Classical Matrix ENNReal NNReal
set_option synthInstance.maxSize 2048

variable {N T k : ℕ} [NeZero N] [NeZero T] {b c δ ε ω ℓ z D t u : ℝ}
  {R : Radii k} {d : MorseParameters} {B : Bond N T → SU2}
  {x : Source N T k → ℝ} {f : (Source N T k → ℝ) → ℝ}
  {V : (Fine N T k → SU2) → ℝ} {v : ℕ → Shell.Row (Source N T k) → ℝ}

def Radii.freeLaw (R : Radii k) (B : Bond N T → SU2) (V : (Fine N T k → SU2) → ℝ)
    (b t E : ℝ) :=
  readLaw (R.density B V b t E (R.normalization N T t)) (R.readout B)

def freeMap (k : ℕ) (B : Bond N T → SU2) (d : MorseParameters) (u : ℝ)
    (f : (Source N T k → ℝ) → ℝ) (x : Source N T k → ℝ) :=
  linksAt (freeReference k B) ∘ globalFree k B d u f x

namespace TrimBounds

theorem decode (h : TrimBounds R d δ ε ω ℓ u)
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c) (hb : 2*b ≤ ε^2)
    (hu : d.Valid N T k (coarseField B) δ f x)
    {y : Source N T k → ℝ} (hy : y ∈ R.region B b ω) :
    freeMap k B d u f x (centeredMorse f x y) = R.readout B y := by
  letI := fineMetric N T k
  have hs := h.toSliceBounds
  have hm := h.no_trim hc hB hb hu hy
  have he := (hu.2.coordinates (d := d)).recover (hs.inside hc hB hu hb hy).le
  rw [freeMap,globalFree,globalInput,Function.comp_apply,Function.comp_apply,Function.comp_apply,
    hm,he,← hs.transfer hc hB hu hb hy,Radii.readout,fiberRead_eq _ _ hy.1.1]
  rfl

theorem overlap (h : TrimBounds R d δ ε ω (2*d.inverse*Shell.radius z t) u)
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c) (hb : 2*b = ε^2)
    (hu : d.Valid N T k (coarseField B) δ f x) (hx : CentralMargin k B d x ε)
    (hV : Continuous V) (hp : ∀ a, 0 < V a) (ht : 0 < t) (hz : 0 < z)
    (hd : Shell.radius z t ≤ d.image) (hr : R.C*z ≤ ω)
    (hv : Shell.Perturbation v 5 9 (Fintype.card (Source N T k) * D) D)
    (heq : ∀ y ∈ R.region B b ω,
      Shell.potential v 5 t.toNNReal (centeredMorse f x y) = R.residual B d f x V t y) :
    ∃ s a : Set (Source N T k → ℝ),
      Shell.Overlap (R.freeLaw B V b t (f x)) t.toNNReal
        (Shell.potential v 5 t.toNNReal) s a (freeMap k B d u f x) ∧
      Shell.box _ (Shell.radius z t) ⊆ s ∧ Shell.box _ z ⊆ a := by
  letI := fineMetric N T k
  have hs := h.toSliceBounds
  have hh := R.valid.localChart (hs.output hc) hB
  have hpos : 0 < Shell.radius z t := by unfold Shell.radius; positivity
  let g := freeMap k B d u f x
  have hg : Measurable g := ((linksAt_continuous _).comp
    (h.free_smooth hc hB hu 1).continuous).measurable
  have ho := (hu.2.coordinates (d := d)).overlap (R.measurable_region (hs.output hc) hB b ω)
    (fun _ => hs.inside hc hB hu hb.le) (Real.toNNReal_pos.mpr ht).ne'
    (R.density_split (b := b) (E := f x) (L := R.normalization N T t) (hs.output hc) hB hV)
    (hv.bounded _).meas inter_subset_right
    (fun _ hy hn => R.density_zero fun ha => hn ⟨ha,hy⟩) (by
      intro y hy
      rw [Shell.weight,one_mul,heq y hy]
      exact hs.density_eq hc hB hb.le hu hp ht hy)
  refine ⟨_,_,⟨ho.image,ho.aux,hg,?_⟩,hu.2.image_box (d := d) hpos hd (hs.inner hc hB hu hb hx),
    normalWindow_box hh.bound.projection hh.chart.decay.le hh.cost.le hz.le hr⟩
  intro E hE
  rw [Radii.freeLaw,ho.change E hE]
  congr 2
  ext w
  simp only [mem_inter_iff,mem_preimage]
  refine and_congr_right fun hw => ?_
  obtain ⟨y,hy,rfl⟩ := hw
  rw [(hu.2.coordinates (d := d)).read_apply (fun _ => hs.inside hc hB hu hb.le) hy,
    h.decode hc hB hb.le hu hy]

end TrimBounds
end KS.Flat
