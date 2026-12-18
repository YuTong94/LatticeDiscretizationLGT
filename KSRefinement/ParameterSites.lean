import KSRefinement.ParameterHard
import KSRefinement.CubeSites

/-!
# Joint site derivatives and derivatives of the constraint matrix

The estimate for a single root includes both the classical interaction
and the higher loop entries. Slice derivatives come from the joint
derivative in a direction with zero logarithm-field component.
-/
noncomputable section
namespace KS
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

namespace Smooth.AtBound
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {p : E × F} {C : ℝ} {f : E × F → G}

theorem vertical (h : AtBound (n+1) f p C) {v : F} (hv : ‖v‖ ≤ 1) :
    AtBound n (fun q => fderiv ℝ (fun z => f (q.1,z)) q.2 v) p C := by
  have hu : ‖((0:E),v)‖ ≤ 1 := norm_prod_le_iff.mpr ⟨by simp,hv⟩
  apply (h.fixedDir_le hu).congr
  filter_upwards [h.smooth.eventually (by simp)] with q hq
  have hd₁ : DifferentiableAt ℝ f q := hq.differentiableAt (by simp)
  rcases q with ⟨a,z⟩
  have hd := hd₁.hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) a z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  exact DFunLike.congr_fun hd.fderiv v

end Smooth.AtBound

namespace Tile.ShellChart
variable {k n i : ℕ} {μ s C : ℝ} {p : LogField × CubeSlice i k}

def jointRoot (i k : ℕ) (μ t : ℝ) (v : Jets) (z : CubeSite i k)
    (p : LogField × CubeSlice i k) :=
  scaledRoot μ t v (site z) (background (i+1) (i+1) k (cubeLinks i p.1) p.2)

theorem joint_root (k : ℕ) (hμ : 0 < μ) :
    ∃ s : ℝ, 0 < s ∧ ∀ n : ℕ, ∀ M : ℝ, 0 ≤ M → ∃ D : ℝ, 0 ≤ D ∧ ∀ i,
    ∀ {t : ℝ} {v : Jets}, |t| ≤ 1 → (∀ d, ‖v d‖ ≤ M) →
    ∀ z p, ‖p‖ < s → AtBound n (jointRoot i k μ t v z) p D := by
  obtain ⟨s,hs⟩ := joint_radius k zero_lt_one
  refine ⟨s,hs.pos,fun n M hm => ?_⟩
  obtain ⟨_,ha,hu⟩ := controlled n
  obtain ⟨C,hc,h⟩ := root_derivatives hμ n (zero_le_one.trans ha)
  obtain ⟨D,_,hd⟩ := absolute_bound n
  refine ⟨AtBound.compCost n (M*C) D,AtBound.compCost_nonneg n (mul_nonneg hm hc) D,?_⟩
  intro i t v ht hv z p hp
  have hh := h (hu (i+1) (i+1) k 1) hv ht (site z)
  have hf : AtBound n (clippedRoot (i+1) (i+1) k μ t v 1 z) (absolute i k p) (M*C) :=
    ⟨hh.amplitude,hh.smooth.contDiffAt,fun l hl => by
      simpa only [one_pow,mul_one] using! hh.estimate l hl (absolute i k p)⟩
  apply (AtBound.comp (f := absolute i k) (x := p) hf (hd i k p (hp.le.trans hs.small))).congr
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hp)] with q hq
  have hq' : ‖q‖ ≤ s := le_of_lt hq
  rw [jointRoot,Function.comp_apply,clippedRoot,
    clipped_inside _ ((hs.size hq').trans_le (min_le_right ..)),hs.realize_eq hq']

def jointMatrix (i k : ℕ) (p : LogField × CubeSlice i k) :=
  hardMatrix (i+1) (i+1) k (cubeLinks i p.1) p.2

theorem joint_matrix (h : AtBound (n+1) (jointHard i k) p C)
    (a : Target (i+1) (i+1)) (b : Source (i+1) (i+1) k) :
    AtBound n (fun q => jointMatrix i k q a b) p C :=
  (h.vertical (Flat.unit_norm b).le).proj a

def cubeBase (i k : ℕ) (x : LogField) :=
  baseMatrix (i+1) (i+1) k (cubeLinks i x)

theorem base_bound (k : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ x : LogField, ‖x‖ < s →
    ∀ a b, AtBound n (fun y => cubeBase i k y a b) x D := by
  obtain ⟨s,hs,h⟩ := joint_hard k
  refine ⟨min s 1,by positivity,fun n => ?_⟩
  obtain ⟨C,hc,hc'⟩ := h (n+1)
  refine ⟨AtBound.compCost n C (max 1 1),AtBound.compCost_nonneg n hc _,
    fun i x hx a b => ?_⟩
  have hz : ‖(x,(0 : CubeSlice i k))‖ < s := by
    rw [Prod.norm_def,norm_zero]
    exact max_lt (lt_min_iff.mp hx).1 hs
  exact AtBound.comp (f := fun y => (y,(0 : CubeSlice i k))) (x := x)
    (joint_matrix (hc' i _ hz) a b) ((AtBound.unitBall (lt_min_iff.mp hx).2.le n).prod
      (AtBound.const (by simp)))

end Tile.ShellChart
end KS
