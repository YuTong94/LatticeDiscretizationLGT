import KSRefinement.AdjustedSpin

/-!
# Rotation covariance and centering after the gauge correction

The expectation vanishes even for two different correlated inputs,
as long as both come from the same color-equivariant normal family.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real Cover
variable {i : ℕ} {p q : ChartData N T k}
open Torus
variable {a : KernelCost} {s C R G μ : ℝ}
open Stencil
variable {b : SU2}
open MeasureTheory

theorem adjustedSecond_color (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m)) (b : SU2) (p q : ChartData N T k) :
    Q.adjustedSecond N T m (dataSpin N T k b p) (dataSpin N T k b q) =
      Flat.spin (fun _ => b) (Q.adjustedSecond N T m p q) := by
  funext e
  rw [Q.adjustedSecond_apply,(Q.full_spin hA ha hc b).2,
    Q.firstTriple_spin hA ha hc,Q.firstTriple_spin hA ha hc,adjustSecond_spin]
  let f := Q.fullSecond N T m p q
  let u := adjustSecond (Q.firstTriple N T m e.1 p) (Q.firstTriple N T m e.1 q)
  have he : colorAt e.1 (Q.adjustedSecond N T m p q) = colorAt e.1 f + u :=
    funext fun d => Q.adjustedSecond_apply m p q (e.1,d)
  change transportL b (colorAt e.1 f) e.2 + transportL b u e.2 =
    transportL b (colorAt e.1 (Q.adjustedSecond N T m p q)) e.2
  rw [he,map_add]
  rfl

theorem noise_color (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m)) (b : SU2) (x : Source N T k → ℝ) :
    Q.noiseFirst N T m (constantSpin N T k b x) =
      Flat.spin (fun _ => b) (Q.noiseFirst N T m x) := by
  have he : dataSpin N T k b (0,x) = (0,constantSpin N T k b x) :=
    Prod.ext (map_zero (targetSpin N T (fun _ => b)).op) rfl
  have hh := (Q.full_spin hA ha hc b).1 ((0:Target N T → ℝ),x)
  rw [he] at hh
  exact hh

theorem spin_half {J : Type} [Fintype J] (d : Fin 3) (v : Colored J → ℝ) :
    Flat.spin (fun _ => halfSpin d) v = Reconstruction.rotate d v :=
  funext fun i => halfSpin_action d i.2 (fun l => v (i.1,l))

theorem noise_half (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m)) (d : Fin 3) (x : Source N T k → ℝ) :
    Q.noiseFirst N T m (Reconstruction.rotate d x) =
      Reconstruction.rotate d (Q.noiseFirst N T m x) := by
  rw [← halfSpin_source,Q.noise_color hA ha hc,spin_half]

variable {I : Type} [Fintype I]

theorem adjusted_centered (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m))
    {L M : (I × Fin 3 → ℝ) →L[ℝ] ChartData N T k} (hl : RespectsColor L) (hm : RespectsColor M)
    (e : Output N T k) :
    (∫ x, Q.adjustedSecond N T m (L x) (M x) e ∂Reconstruction.normals (I × Fin 3)) = 0 := by
  let J (x : I × Fin 3 → ℝ) (j : Fin 3) := Q.adjustedSecond N T m (L x) (M x) (e.1,j)
  refine Reconstruction.equivariant_centered J
    (fun j => Reconstruction.bilinear_integrable (Q.adjustedSecond N T m) L M (e.1,j)) ?_ e.2
  intro d x j
  unfold J
  rw [hl,hm,Q.adjustedSecond_color hA ha hc,spin_half]
  rfl

end KS.Tile.ShellChart
