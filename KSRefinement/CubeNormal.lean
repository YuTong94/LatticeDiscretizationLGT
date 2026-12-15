import KSRefinement.CubeSplitting

/-!
# Joint estimate for the auxiliary normal energy

We differentiate the projected square norm before evaluation at
the center. Its value at the center alone would not control these
partial derivatives.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


open Decay
variable {v : ℕ → ℝ}

theorem SplittingBounds.projection (h : SplittingBounds k n s u v) (i : ℕ)
    {p : LogField × CubeSlice i k} (hp : ‖p‖ < s) (ht : ‖p‖ ≤ 1) :
    EntryBound n (fun y => flatProjection (cubeBase i k y.1)) p
      (AtBound.compCost n (productCost n (targetSize i) (v i) (u i)) 1) := by
  have hl := (norm_fst_le p).trans_lt hp
  have ha := (h.right i p.1 hl).mul (h.left i p.1 hl)
  refine (EntryBound.comp (g := Prod.fst) (x := p) ha (AtBound.unitBall ht n).fst).congr ?_
  exact Eventually.of_forall fun y => (normal_projection (cubeBase i k y.1)).symm

theorem SplittingBounds.penalty (h : SplittingBounds k n s u v) :
    ∃ w : ℕ → ℝ, Subexponential w ∧ ∀ i p, ‖p‖ < min s 1 →
    AtBound n (cubeNormal i k) p (w i) := by
  have h₁ := Subexponential.const zero_le_one
  have h₂ := (target_majorant.productCost h.inverse h.base n).compose h₁ n
  have h₃ := (source_majorant k).productCost h₂ h₁ n
  refine ⟨_,(Subexponential.const (abs_nonneg (1/2:ℝ))).mul
    ((source_majorant k).productCost h₃ h₃ n),fun i p hp => ?_⟩
  obtain ⟨hs,ht⟩ := lt_min_iff.mp hp
  have hz := (h.projection i hs ht.le).mulVec (AtBound.unitBall ht.le n).snd
  let V (y : LogField × CubeSlice i k) := flatProjection (cubeBase i k y.1) *ᵥ y.2
  have he := AtBound.total (f := fun j y => V y j * V y j)
    (fun j => (hz.proj j).mul (hz.proj j))
  refine (he.smul (1/2)).congr (Eventually.of_forall fun y => ?_)
  rw [cubeNormal,readB,coarseField,(Torus.chart _ _).pack_read,normalEnergy,mass]
  simp only [smul_eq_mul,sq,V,cubeBase,cubeLinks]
  ring

include Q in
theorem penalty_bound (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ w : ℕ → ℝ, Subexponential w ∧ ∀ i p, ‖p‖ < s →
      AtBound n (cubeNormal i k) p (w i) := by
  obtain ⟨s,hs,_,_,h⟩ := Q.splitting_bounds n
  exact ⟨min s 1,lt_min hs zero_lt_one,h.penalty⟩

end KS.Tile.ShellChart
