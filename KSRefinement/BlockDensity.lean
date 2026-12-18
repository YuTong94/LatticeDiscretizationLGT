import KSRefinement.UniformPatch

/-!
# The continuous density of one physical grouped block

A single small curvature threshold handles the input and the output.
The grouping and the radius can be fixed before the periods, the
weights and the Gaussian variance.
-/
noncomputable section
namespace KS
open Axial Wilson Cube Grid Torus MeasureTheory Decay Set
open scoped Classical ENNReal NNReal Matrix

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T]

theorem Trial.open_support (N T : ℕ) [NeZero N] [NeZero T] (d : ℝ) :
    IsOpen (support N T d) := by
  have he : support N T d = ⋂ (p : Point N T) (i : Fin 3) (j : Fin 3),
      {U | Axial.cost (face (lift U) (site p) i j) < d} := by
    ext U
    simp only [support,mem_preimage,Tile.good,mem_ofPred_eq,mem_iInter]
    refine ⟨fun h p => h (site p),fun h x i j => ?_⟩
    simpa only [face,lift,project_step,project_site] using h (project N T x) i j
  rw [he]
  exact isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_lt
      (Tile.cost_continuous.comp ((Tile.face_continuous (site p) i j).comp continuous_lift))
      continuous_const

namespace Flat

def retainedFree (N T k : ℕ) (b : ℝ) : Set (Fine N T k → SU2) :=
  insertFree ⁻¹' Trial.support _ _ b

def retainedOutput (N T : ℕ) (c : ℝ) : Set (Bond N T → SU2) :=
  (chart N T).pack ⁻¹' Trial.support _ _ c

theorem open_free (N T k : ℕ) [NeZero N] [NeZero T] (b : ℝ) :
    IsOpen (retainedFree N T k b) :=
  (Trial.open_support _ _ b).preimage (cont_insertFree ..)

theorem open_output (N T : ℕ) [NeZero N] [NeZero T] (c : ℝ) :
    IsOpen (retainedOutput N T c) :=
  (Trial.open_support _ _ c).preimage (chart N T).cont_back

def blockValue (k : ℕ) (r d : ℝ) (t : ℝ≥0)
    (V : (Fine N T k → SU2) → ℝ) (B : Bond N T → SU2) :=
  centerValue (freeReference k B) (baseMatrix N T k (coarseField B))
    (hard N T k (coarseField B)) r d d t V

structure BlockRadius (k : ℕ) (r d a σ g η C : ℝ) : Prop where
  size : PatchSize k r d a σ
  chart : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B : Bond N T → SU2, Axial.Regular σ (coarseField B) →
    HardChart N T k (coarseField B) r g η C

theorem block_radius (k : ℕ) : ∃ r d a σ g η C, BlockRadius k r d a σ g η C := by
  obtain ⟨r,g,η,C,hr,_,_,_,_,ho⟩ := hard_chart k
  obtain ⟨d,a,σ,h⟩ := patch_size k hr
  refine ⟨r,d,a,σ,g,η,C,h,?_⟩
  intro N T _ _ B hb
  exact ho N T (coarseField B) (repeats _) (hb.weaken (h.inside.trans h.outer))

variable {r d a σ g η C b c : ℝ} {t : ℝ≥0} {V : (Fine N T k → SU2) → ℝ}

theorem BlockRadius.density (h : BlockRadius k r d a σ g η C) (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2)
    (ht : t ≠ 0) (hV : Continuous V) (hv : ∀ u, 0 ≤ V u)
    (hs : ∀ u, u ∉ retainedFree N T k b → V u = 0) :
    PatchDensity (pushLaw (blockOutput k) V) (RP.Cut.law (Bond N T)) (retainedOutput N T c)
      (blockValue k r d t V) := by
  apply moving_density (p := finePos N T k) (open_output N T c) hV hv hs ht
  intro B hB
  have he : Axial.Regular σ (coarseField B) := belongs h.size.curvature hc hB
  have hf : ∀ u ∈ retainedFree N T k b, Axial.Regular σ (freeField k u) :=
    fun _ hu => belongs h.size.curvature hb hu
  have hu := h.chart N T B he
  exact ⟨_,_,_,_,d,d,r,η,g,h.size.patch he hf,hu.chart,h.size.outer,hu.bound.gap,hu.gap,rfl⟩

end Flat
end KS
