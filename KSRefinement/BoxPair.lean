import KSRefinement.BoxConstraint

/-!
# Simultaneous row and column comparison for banded matrices

In a row at depth greater than twice the range, every possibly
nonzero coefficient has both endpoints at depth at least the range.
-/
noncomputable section
namespace KS.Decay.BoxMap
open Real Matrix Finset
open scoped Classical Matrix

variable {I I' J J' Z W : Type} [Fintype J] [Fintype I'] [Fintype J']
  [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {p' : I' → W} {q : J → Z} {q' : J' → W}
  {z : Z} {y : W} {R L η C : ℝ}

theorem deep_rows (e : BoxMap p p' z y R) (f : BoxMap q q' z y R)
    {A : Matrix I J ℝ} {B : Matrix I' J' ℝ}
    (ha : ∀ i, ∑ j, |A i j| ≤ C) (hb : ∀ i, ∑ j, |B i j| ≤ C)
    (hx : Band p q L A) (hy : Band p' q' L B) (hl : 0 ≤ L) (hη : 0 ≤ η) (hc : 0 ≤ C)
    (he : ∀ i, dist z (p i) + L ≤ R → ∀ j, dist z (q j) + L ≤ R →
      A i j = B (e.send i) (f.send j)) :
    Transfers p z R η (exp (η*(L+L))*(C+C)) e.mat f.mat A B := by
  refine e.finite_range f ha hb (fun i j h => (hy i j h).trans (le_add_of_nonneg_right hl))
    (by positivity) hη hc hc ?_
  intro i hi j hj
  by_cases h : dist z (q j) + L ≤ R
  · exact he i (by linarith) j h
  have h₁ : A i j = 0 := by
    by_contra hn
    linarith only [hi,h,(dist_triangle z (p i) (q j)),hx _ _ hn]
  have h₂ : B (e.send i) (f.send j) = 0 := by
    by_contra hn
    have ht := dist_triangle y (p' (e.send i)) (q' (f.send j))
    rw [e.radial i (by linarith),f.radial j hj] at ht
    linarith only [hi,h,ht,hy _ _ hn]
  rw [h₁,h₂]

end KS.Decay.BoxMap

namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay Real
open scoped Classical Matrix

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R η C : ℝ} {B V : Links}
  {x : Source N T k → ℝ} {w : Source M P k → ℝ}

def edgeCost (η C : ℝ) := exp (η*(4+4))*(C+C)

theorem Agrees.transfer (h : Agrees z y R B V) (hz : Fits N T R) (hy : Fits M P R)
    (he : Matches z y R x w) (hb : Repeats N T B) (hv : Repeats M P V)
    (hx : DifferentiableAt ℝ (Flat.hard N T k B) x)
    (hw : DifferentiableAt ℝ (Flat.hard M P k V) w)
    (ha : ExpRows (coarsePos N T) (finePos N T k) 1 C (hardMatrix N T k B x))
    (ha' : ExpRows (finePos N T k) (coarsePos N T) 1 C (hardMatrix N T k B x)ᵀ)
    (hd : ExpRows (coarsePos M P) (finePos M P k) 1 C (hardMatrix M P k V w))
    (hd' : ExpRows (finePos M P k) (coarsePos M P) 1 C (hardMatrix M P k V w)ᵀ)
    (hη : 0 ≤ η) (hc : 0 ≤ C) :
    let E := coarseMap z y hz hy
    let F := fineMap k z y hz hy
    let A := hardMatrix N T k B x
    let D := hardMatrix M P k V w
    Transfers (coarsePos N T) (Flat.position z) R η (edgeCost η C) E.mat F.mat A D ∧
    Transfers (finePos N T k) (Flat.position z) R η (edgeCost η C) F.mat E.mat Aᵀ Dᵀ := by
  exact ⟨(coarseMap z y hz hy).deep_rows (fineMap k z y hz hy) (ha.plain zero_le_one)
    (hd.plain zero_le_one) (hard_band hx) (hard_band hw) (by norm_num) hη hc
    (fun i hi j hj => h.entry hz hy he hb hv i hi j (by linarith) hx hw),
    (fineMap k z y hz hy).deep_rows (coarseMap z y hz hy) (ha'.plain zero_le_one)
    (hd'.plain zero_le_one) (hard_band hx).transpose (hard_band hw).transpose
    (by norm_num) hη hc (fun j hj i hi => h.entry hz hy he hb hv i hi j (by linarith) hx hw)⟩

end KS.Tile.Box
