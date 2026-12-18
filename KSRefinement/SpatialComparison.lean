import KSRefinement.StencilPair
import KSRefinement.FieldComparison
import KSRefinement.FlowTransfer

/-!
# A deterministic comparison problem for the two physical spatial configurations

The data here consist only of ordinary real functions on periodic spatial
lattices. The field determines every input link by the half-angle convention.
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Finset KS.Maximal
variable {I : Type} [Fintype I] {f : Data N}

def links (f : Data N) : Wilson.Config N :=
  fun x i => Cube.rotate fun c => mesh N * f (i,c) x

def Comparison (p : Model N) (γ : List Wilson.Rectangle)
    (Q : ∀ i : ℕ, Stencil (N*2^i) I) (A c : ℝ) : Prop :=
  ∀ i j : ℕ, j ≤ i → ∀ (f : Data (N*2^i)) (g : Data (N*2^j)) (L : ℝ),
    PairData (Q i) (Q j) (2^(i-j)) f g L →
    let b := mesh (N*2^j)
    let δ := b^(1/10:ℝ)
    b^2 ≤ δ → δ * (1+L)^(1000000:ℕ) ≤ c →
    |p.insertion γ i (links f) - p.insertion γ j (links g)| ≤
      Real.exp (A * (1+L)^(1000000:ℕ)) *
        FlowTransfer.budget b δ (mismatch (2^(i-j)) δ f g)

open Real

theorem mesh_exp (N : ℕ) [NeZero N] (i : ℕ) :
    mesh (N*2^i) = exp (-level N i) := by
  rw [exp_neg,Trial.mesh]
  rfl

theorem match_exp (N : ℕ) [NeZero N] (i : ℕ) :
    mesh (N*2^i)^(1/10:ℝ) = exp (-level N i/10) := by
  rw [mesh_exp,← exp_mul,show -level N i*(1/10) = -level N i/10 by ring]

theorem Comparison.good {p : Model N} {γ : List Wilson.Rectangle}
    {Q : ∀ i : ℕ, Stencil (N*2^i) I} {c L z J : ℝ}
    (h : Comparison p γ Q A c) {i j : ℕ} (hi : j ≤ i)
    {f : Data (N*2^i)} {g : Data (N*2^j)}
    (hd : PairData (Q i) (Q j) (2^(i-j)) f g L) (hsize : L ≤ J * exp (10*z)) (hAJ : A ≤ J) :
    Good J c (level N j) z |p.insertion γ i (links f) - p.insertion γ j (links g)| := by
  refine ⟨L,mismatch (2^(i-j)) (mesh (N*2^j)^(1/10:ℝ)) f g,
    hd.fine.one,hsize,hd.match_bound.trans ?_,?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hd.fine.nn
    rw [mesh_exp,← exp_mul,exp_le_exp]
    linarith only [Trial.nonneg N j]
  have he := h i j hi f g L hd
  dsimp only at he
  rw [match_exp,mesh_exp] at he
  rw [match_exp]
  intro hb hs
  have hq := he hb hs
  exact hq.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAJ (by have := hd.fine.nn; positivity)))
    (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hq) (exp_pos _)))

end KS.SpatialFlow

namespace KS.Tile.Route
open SpatialFlow
variable {N T n k : ℕ} [NeZero N] [NeZero T]

theorem sample_links (R : Route N T n k) (p : Model N) (γ : List Wilson.Rectangle)
    (j : ℕ) (w : R.Fields) :
    R.sample p γ j w = p.insertion γ (R.L j).i (links (R.planeData j w)) := rfl

end KS.Tile.Route
