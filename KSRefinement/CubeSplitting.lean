import KSRefinement.EntryInverse
import KSRefinement.TrialRepresentation

/-!
# Joint estimates for the orthogonal splitting of the hard constraint

The two dimensions of the Jacobian grow at most cubically along
cubic tori. We use the actual Gram gap and inverse rows at the
base field for all orders of differentiation.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


open Decay

abbrev CubeSource (i k : ℕ) := Source (i+1) (i+1) k
abbrev CubeTarget (i : ℕ) := Target (i+1) (i+1)

def sourceSize (k i : ℕ) : ℝ := Fintype.card (CubeSource i k)
def targetSize (i : ℕ) : ℝ := Fintype.card (CubeTarget i)

theorem source_majorant (k : ℕ) : Subexponential (sourceSize k) := by
  apply ((Subexponential.const (by norm_num : (0:ℝ) ≤ 9)).mul (sites_majorant k)).mono
  · intro i
    unfold sourceSize
    positivity
  intro i
  simpa only [sites,Grid.count,Nat.cast_mul,Trial.volume] using! source_card (i+1) (i+1) k

theorem target_majorant : Subexponential targetSize := by
  let v := Subexponential.index.add (Subexponential.const zero_le_one)
  apply (((v.mul v).mul v).mul (Subexponential.const (by norm_num : (0:ℝ) ≤ 9))).mono
  · intro i
    unfold targetSize
    positivity
  intro i
  change (Fintype.card ((Point (i+1) (i+1) × Fin 3) × Fin 3) : ℝ) ≤ _
  rw [Fintype.card_prod,Fintype.card_prod,Grid.count,Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

def cubeSection (i k : ℕ) (x : LogField) := normal (cubeBase i k x)

structure SplittingBounds (k n : ℕ) (s : ℝ) (u v : ℕ → ℝ) : Prop where
  base : Subexponential u
  inverse : Subexponential v
  left : ∀ i x, ‖x‖ < s → EntryBound n (cubeBase i k) x (u i)
  right : ∀ i x, ‖x‖ < s → EntryBound n (cubeSection i k) x (v i)

theorem small_cube : 0 < Q.P.σ/2/12 := by have hp := Q.P.small; positivity

include Q in
theorem splitting_bounds (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u v, SplittingBounds k n s u v := by
  obtain ⟨s,hs,h⟩ := base_bound k
  obtain ⟨D,hd,hb⟩ := h n
  have hu := Subexponential.const hd
  have hg := (source_majorant k).productCost hu hu n
  have hv := target_majorant.inverseCost hg (Subexponential.const Q.R.positive.2.1.le) n
  refine ⟨min s (Q.P.σ/2/12),lt_min hs Q.small_cube,_,_,
    hu,target_majorant.productCost hu hv n,fun i x hx =>
      ⟨hd,hb i x (lt_min_iff.mp hx).1⟩,fun i x hx => ?_⟩
  have hc := Q.chart_lift (Q.cube_near i (lt_min_iff.mp hx).2.le)
  have hl : EntryBound n (cubeBase i k) x D := ⟨hd,hb i x (lt_min_iff.mp hx).1⟩
  have h₁ := hl.mul hl.transpose
  have h₂ := h₁.inverse_rows (hc.bound.gap.det_unit hc.gap).ne_zero
    Q.R.positive.1.le hc.cost.le hc.bound.inverse
  exact hl.transpose.mul h₂

end KS.Tile.ShellChart
