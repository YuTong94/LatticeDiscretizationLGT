import KSRefinement.TiltSlopeLocality
import KSRefinement.InteriorFamily
import KSRefinement.CubeTilt

/-!
# Uniform background derivatives for a single fluctuation slope

The volume factor from a direct differentiation is removed by
comparing each centered coordinate to a copy in the preceding cube.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real

def cubeSlope (m j i : ℕ) (e : Source (i+1) (i+1) k) (x : LogField) :=
  Q.axisSlope m j (cubeInput i x) e

theorem cube_slope_majorant (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
      ∀ m j i e x, ‖x‖ < s → AtBound n (Q.cubeSlope m j i e) x (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.tilt_derivatives hA (n+1)
  have h₁ := Subexponential.const zero_le_one
  refine ⟨min s 1,lt_min hs zero_lt_one,_,hu.compose (h₁.max h₁) n,?_⟩
  intro m j i e x hx
  obtain ⟨ht,hx'⟩ := lt_min_iff.mp hx
  have he := (h m j i x ht).vertical (Flat.unit_norm e).le
  exact AtBound.comp (f := fun y => (y,(0:CubeSlice i k))) (x := x)
    he ((AtBound.unitBall hx'.le n).prod (AtBound.const (by simp)))

theorem cube_slope_bounds (hA : A.Regular) (ha : Q.R.Adequate) (n : ℕ) :
    ∃ s C : ℝ, 0 < s ∧ 0 ≤ C ∧ ∀ m j i e, pairRoot (i+1) (i+1) k e = 0 →
      ∀ x, ‖x‖ < s → AtBound n (Q.cubeSlope m j i e) x C := by
  obtain ⟨s,hs,a,h⟩ := Q.axis_slope_locality hA ha
  obtain ⟨t,ht,u,hu,hb⟩ := Q.cube_slope_majorant hA (n+1)
  let R := min t (s/12)
  have hr : 0 < R := lt_min ht (by positivity)
  let b : KernelCost := ⟨a.rate/2,a.size,half_pos a.pos,a.nonneg⟩
  obtain ⟨C,hC,hc⟩ := interior_family (E := LogField) n b (half_lt_self hr) hu
  refine ⟨R/2,C,half_pos hr,hC,?_⟩
  intro m j i e he
  let P := fun i (f : LogField → ℝ) => ∃ l, pairRoot (i+1) (i+1) k l = 0 ∧
    f = Q.cubeSlope m j i l
  apply hc P _ _ i _ ⟨e,he,rfl⟩
  · rintro i f ⟨l,_,rfl⟩ x hx
    exact hb m j i l x (hx.trans_le (min_le_left ..))
  rintro i f ⟨l,hl,rfl⟩
  let l' := copyAxis k (0 : Point (i+2) (i+2)) (0 : Point (i+1) (i+1)) l
  have hl' : pairRoot (i+1) (i+1) k l' = 0 := by
    unfold l'
    rw [pairRoot_copy,hl,copy_center]
  refine ⟨_,⟨l',hl',rfl⟩,fun x hx => ?_⟩
  have hz : Box.Fits (i+1+1) (i+1+1) ((i:ℝ)/2) := by
    constructor <;> push_cast <;> linarith
  have hy : Box.Fits (i+1) (i+1) ((i:ℝ)/2) := by
    constructor <;> push_cast <;> linarith
  have hv := angles_small (hx.le.trans (min_le_right t (s/12)))
  rw [Real.norm_eq_abs]
  change _ ≤ a.size * exp (-(a.rate/2)*i)
  rw [show -(a.rate/2)*(i:ℝ) = -a.rate*(i/2:ℝ) by ring]
  exact h _ _ _ _ m j _ _ (hv.regular 0) (hv.regular 0) 0 0 _ (by positivity) hz hy
    (periodic_match hz hy 0 0 (fun _ _ => rfl)) l hl

end KS.Tile.ShellChart
