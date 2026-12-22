import KSRefinement.CubeTerm

/-!
# Joint estimates for the total tilt and the uncontracted coefficient

All factors from the finite sums are bounded by the dimensions of
the two lattices and of their free slices.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


open Decay

def tiltSize (k i : ℕ) : ℝ := Fintype.card (CubeTilt i k)

theorem tilt_majorant (k : ℕ) : Subexponential (tiltSize k) := by
  have hf := (source_majorant k).mono
    (fun i => Nat.cast_nonneg (α := ℝ) (Fintype.card (Fine (i+1) (i+1) k)))
    (fun i => free_card (i+1) (i+1) k)
  change Subexponential (fun i => tiltSize k i)
  simp only [tiltSize,CubeTilt,TiltRoot,Fintype.card_sum,Nat.cast_add]
  exact (source_majorant k).add (hf.add (sites_majorant k))

def coarseSize (i : ℕ) : ℝ := Fintype.card (Point (i+1) (i+1))

theorem coarse_majorant : Subexponential coarseSize := by
  simpa only [coarseSize,sites,pow_zero,mul_one] using! sites_majorant 0

def cubeTilt (m j i : ℕ) (p : CubeData i k) := Q.tilt m (cubeInput i p.1) j p.2

theorem tilt_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m j i x, ‖x‖ < s → AtBound n (Q.cubeTilt m j i) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.term_derivatives hA n
  obtain ⟨b,hb,v,hv,hq⟩ := Q.gram_root_derivatives n
  have hg := (coarse_majorant.mul hv).compose (Subexponential.const zero_le_one) n
  refine ⟨min (min a b) (min 1 (Q.P.σ/2/12)),
    lt_min (lt_min ha hb) (lt_min zero_lt_one Q.small_cube),_,
    hg.add ((tilt_majorant k).mul hu),fun m j i x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp hx).1
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp (lt_min_iff.mp hx).2
  let G (y : LogField) := if j = 0 then ∑ z, gramRoot k (cubeInput i y) z else 0
  have hG : AtBound n G x (coarseSize i * v i) := by
    unfold G
    split
    · exact AtBound.total (f := fun z y => gramRoot k (cubeInput i y) z) (hq i x h₂).2
    exact AtBound.const (by rw [norm_zero]; exact (coarse_majorant.mul hv).nonneg i)
  have hz : ‖(x,(0:CubeSlice i k))‖ ≤ 1 := norm_prod_le_iff.mpr ⟨h₃.le,by simp⟩
  have hh := AtBound.comp (f := Prod.fst) (x := (x,0)) hG (AtBound.unitBall hz n).fst
  have hr := AtBound.total (f := Q.cubeTerm m j i) (fun r => hp m j i r x h₁)
  refine (hh.add hr).congr ?_
  filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds h₂),
    Q.root_neighborhood i h₄] with y hy he
  simp only [cubeTilt,Q.tilt_eq (Q.regular he.1) j,gram_sum (hq i y.1 hy).1,G,
    Function.comp_apply,cubeTerm]

theorem origin_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m j i x, ‖x‖ < s → ∀ z, AtBound n
      (fun y => Q.atOrigin m (cubeInput i y) j z) x (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.term_derivatives hA n
  have h₁ := Subexponential.const zero_le_one
  refine ⟨min a 1,lt_min ha zero_lt_one,_,
    (tilt_majorant k).mul (hu.compose (h₁.max h₁) n),fun m j i x hx z => ?_⟩
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hx
  exact collect_bound (f := fun y r => Q.term m (cubeInput i y) j r 0)
    (tiltRoot (i+1) (i+1) k) (fun r => AtBound.comp
      (f := fun y => (y,(0:CubeSlice i k))) (x := x) (hp m j i r x h₂)
      ((AtBound.unitBall h₃.le n).prod (AtBound.const (by simp)))) z

end KS.Tile.ShellChart
