import KSRefinement.WilsonNonlinearDefect
import KSRefinement.HeatComparisonIntegral

/-!
# The restart time and the norm for the two-grid comparison
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Finset Smooth Set
variable {M m : ℕ} [NeZero M] {f : Data N} {a : Vertex N} {b : Vertex M} {A B E K t τ : ℝ}
open Real
variable {Y : ℝ → Data N} {δ u : ℝ}
variable {Z : ℝ → Data M} {g : Data M} {s : ℝ}

structure Restart (f : Data N) (g : Data M) (Y : ℝ → Data N) (Z : ℝ → Data M)
    (m : ℕ) (K τ δ : ℝ) : Prop where
  fine : Early f K τ Y
  coarse : Early g K τ Z
  aligned : N = M*m
  heat_cost : comparisonCost ≤ K
  pos : 0 < δ
  time : δ ≤ τ
  mesh_eq : mesh M = δ^10
  linear : mismatch m δ f g ≤ K * δ^(17/100:ℝ)

def distanceAt (m : ℕ) (Y : ℝ → Data N) (Z : ℝ → Data M) (t : ℝ) :=
  Z t - sample M N m (Y t)

def weightedGap (b : Vertex M) (δ t : ℝ) (v : Data M) :=
  t^(1/5:ℝ) * para b (t-δ) v

theorem weightedGap_add (b : Vertex M) (hδ : 0 ≤ δ) (ht : δ ≤ t) (x y : Data M) :
    weightedGap b δ t (x+y) ≤ weightedGap b δ t x + weightedGap b δ t y := by
  rw [weightedGap,weightedGap,weightedGap,← mul_add]
  exact mul_le_mul_of_nonneg_left (para_add b (sub_nonneg.mpr ht) _ _)
    (Real.rpow_nonneg (hδ.trans ht) _)

theorem weightedGap_sub (b : Vertex M) (hδ : 0 ≤ δ) (ht : δ ≤ t) (x y : Data M) :
    weightedGap b δ t (x-y) ≤ weightedGap b δ t x + weightedGap b δ t y := by
  have he : weightedGap b δ t (-y) = weightedGap b δ t y := by
    simp [weightedGap,para,Flow.parabolicNorm]
  rw [sub_eq_add_neg,← he]
  exact weightedGap_add _ hδ ht _ _

theorem weightedGap_le (b : Vertex M) (ht : t ∈ Icc δ τ) (hu : τ ≤ 1)
    (hp : 0 ≤ δ) (v : Data M) : weightedGap b δ t v ≤ para b (t-δ) v :=
  mul_le_of_le_one_left ((norm_nonneg _).trans (para_value b (sub_nonneg.mpr ht.1) _))
    (Real.rpow_le_one (hp.trans ht.1) (ht.2.trans hu) (by norm_num))

theorem weightedGap_cont (b : Vertex M) (δ : ℝ) {r : Set ℝ} (hc : ContinuousOn Z r) :
    ContinuousOn (fun t => weightedGap b δ t (Z t)) r :=
  (continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))).mul
    (para_cont b hc (continuousOn_id.sub continuousOn_const))

theorem para_sample (hn : N = M*m) (hb : step b) (ht : 0 ≤ t) :
    ∃ a : Vertex N, step a ∧ ∀ x : Data N, para b t (sample M N m x) ≤ para a t x := by
  obtain ⟨a,ha,he⟩ := paired_step hn hb
  refine ⟨a,ha,fun x => ?_⟩
  unfold para Flow.parabolicNorm
  rw [D_sample hn he]
  exact add_le_add (sample_bound M m x) (mul_le_mul_of_nonneg_left
    ((sample_bound ..).trans (longD_norm hn _ _)) (Real.rpow_nonneg ht _))

namespace Restart

variable (h : Restart f g Y Z m K τ δ)
include h

theorem scale : Scale K := h.fine.scale
theorem start : δ ∈ Ioc 0 τ := ⟨h.pos,h.time⟩
theorem unit : τ ≤ 1 := h.fine.time.unit
theorem small : δ ≤ 1 := h.time.trans h.unit

theorem mesh_le_time : mesh M ≤ δ := by
  rw [h.mesh_eq]
  exact pow_le_of_le_one h.pos.le h.small (by decide)

theorem absorb {p : ℝ} (hp : -2 ≤ p) :
    mesh M * δ^p ≤ δ^(17/100:ℝ) := by
  rw [h.mesh_eq,← Real.rpow_natCast,← Real.rpow_add h.pos]
  exact Real.rpow_le_rpow_of_exponent_ge h.pos h.small (by norm_num; linarith)

theorem continuous : ContinuousOn (distanceAt m Y Z) (Icc 0 τ) :=
  h.coarse.continuous.sub ((sample M N m).continuous.comp_continuousOn h.fine.continuous)

end Restart
end KS.SpatialFlow.Local
