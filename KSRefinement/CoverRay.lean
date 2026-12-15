import KSRefinement.CoverCoefficient

/-!
# The localized curve used for Taylor expansion

The variables in the limiting function are the actual logarithms on
the cover, set to zero beyond the cutoff. Along the interval the
finite approximants all have small plaquettes. The value at the
origin is independent of the background and the chosen root.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube Box Real
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {N T M P k m l : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U : SpaceTime N T} {V X : Angles} {z : Point N T} {y : Point M P}
  {R s δ : ℝ} {Q : ShellChart A k} {Y : Q.Assignment}

def Assignment.coverRay (Y : Q.Assignment) (m l : ℕ) (V : Angles) (u : ℝ) :=
  Y.coverRoot m l (u • V)

theorem Assignment.coverRay_zero (Y : Q.Assignment) (m l : ℕ) (V : Angles) :
    Y.coverRay m l V 0 = Y.coverRoot m l 0 := by rw [coverRay,zero_smul]

namespace CoverControl
open Assignment
variable (H : CoverControl Y)

theorem ray_limit (hv : Small (H.radius/12) V) (m : ℕ) (hl : l ∈ Finset.range 6)
    {u : ℝ} (hu : |u| ≤ 1) :
    Tendsto (fun n => Y.periodicRoot m l (u • V) n) atTop (𝓝 (Y.coverRay m l V u)) :=
  H.limit (hv.scale hu) _ hl

theorem ray_compare (hv : Small (H.radius/12) V) (hx : Small (H.radius/12) X)
    (hr : 0 ≤ R) (he : ∀ e : Cover.Edge, (Cover.size e.1:ℝ) ≤ R → V e = X e)
    (m : ℕ) (hl : l ∈ Finset.range 6) {u : ℝ} (hu : |u| ≤ 1) :
    |Y.coverRay m l V u - Y.coverRay m l X u| ≤ H.cost.size * exp (-H.cost.rate*R) :=
  H.locality (hv.scale hu) (hx.scale hu) hr (fun e h => by rw [Pi.smul_apply,Pi.smul_apply,he e h])
    _ hl

theorem tree_compare (hc : ColorInvariant S.μ (A.atRatio m))
    (hu : Axial.Regular δ (lift U)) (hd : 0 ≤ δ) (hs : δ ≤ H.radius)
    (hr : 0 ≤ R) (hz : Box.Fits N T (R+1)) (hδ : 2*R*δ < Chart.width/4)
    (hv : Small (H.radius/12) (treeInput R (site z) (lift U))) (hl : l ∈ Finset.range 6) :
    |Y.outputRoot m U z l - Y.coverRay m l (treeInput R (site z) (lift U)) 1| ≤
      H.cost.size * exp (-H.cost.rate*R) := by
  let g := (patchFrame z (lift U))⁻¹
  have hp : Period N T g := (patch_period _ _).inverse
  let W := spacetimeGauge (Grid.restrict N T g) U
  have hw : lift W = Axial.gauge g (lift U) := by
    unfold W
    rw [lift_gauge,extend_restrict hp]
  rw [H.gauge N T m hc U (hu.weaken hs) W g hp hw,coverRay,one_smul]
  refine H.compare_cover (U := W) (by rw [hw]; exact (hu.gauge g).weaken hs) hv hr
    (hz.lower (le_add_of_nonneg_right zero_le_one)) ?_ m hl
  intro e he
  rw [hw,frame_read hz _ _ e he,treeInput,if_pos he]
  exact (rotate_angle (((hu.tree hd _ e).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he zero_le_two) hd)).trans_lt hδ)).symm

theorem color (hc : ColorInvariant S.μ (A.atRatio m)) (a : Wilson.SU2)
    (hv : Small (H.radius/12) V) (l : ℕ) :
    Y.coverRoot m l (fun e => Cube.transport a (V e)) = Y.coverRoot m l V := by
  have he : Y.periodicRoot m l (fun e => Cube.transport a (V e)) = Y.periodicRoot m l V := by
    funext n
    refine (H.gauge _ _ m hc _ (hv.regular 0) _ (fun _ => a) (fun _ _ _ => rfl) ?_ 0 l).symm
    funext e
    simp only [lift,Box.periodic,oriented_pack,Axial.gauge,Cube.rotate_transport]
  rw [coverRoot,coverRoot,he]

end CoverControl
end KS.Tile.ShellChart
