import KSRefinement.ReconstructionColor
import KSRefinement.NormalBilinear

/-!
# Exact cancellation of the one-step quadratic term

Both slots of the Hessian can receive linear combinations of
one and the same unrestricted normal family. They may select
different scale ranges. Only equivariance under the three
coordinate half-turns is required of these linear maps.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real
open Cover
variable {i : ℕ} {p q : ChartData N T k}

open MeasureTheory
variable {I : Type} [Fintype I]

def RespectsColor (L : (I × Fin 3 → ℝ) →L[ℝ] ChartData N T k) : Prop :=
  ∀ d x, L (Reconstruction.rotate d x) = dataSpin N T k (halfSpin d) (L x)

omit [Fintype I] in
theorem linear_spin (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m)) (i : ℕ)
    {L : (I × Fin 3 → ℝ) →L[ℝ] ChartData N T k} (hl : RespectsColor L)
    (d : Fin 3) (x : I × Fin 3 → ℝ) :
    Q.firstAngle N T m i (L (Reconstruction.rotate d x)) =
      Reconstruction.rotate d (Q.firstAngle N T m i (L x)) := by
  rw [hl,(Q.taylor_spin hA ha hc _ i).1,halfSpin_source]

theorem second_centered (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m)) (i : ℕ)
    {L M : (I × Fin 3 → ℝ) →L[ℝ] ChartData N T k} (hl : RespectsColor L) (hm : RespectsColor M)
    (e : Source N T k) :
    (∫ x, Q.secondAngle N T m i (L x) (M x) e ∂Reconstruction.normals (I × Fin 3)) = 0 := by
  let J (x : I × Fin 3 → ℝ) (j : Fin 3) := Q.secondAngle N T m i (L x) (M x) (e.1,j)
  refine Reconstruction.equivariant_centered J
    (fun j => Reconstruction.bilinear_integrable (Q.secondAngle N T m i) L M (e.1,j)) ?_ e.2
  intro d x j
  unfold J
  rw [hl,hm,(Q.taylor_spin hA ha hc _ i).2,halfSpin_source]
  rfl

theorem quadratic_centered (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m)) (i : ℕ)
    {L : (I × Fin 3 → ℝ) →L[ℝ] ChartData N T k} (hl : RespectsColor L)
    (e : Source N T k) :
    (∫ x, Q.quadraticAngle m i (L x) e ∂Reconstruction.normals (I × Fin 3)) = 0 := by
  simp only [quadraticAngle,Pi.smul_apply,smul_eq_mul,integral_const_mul,
    Q.second_centered hA ha hc i hl hl e,mul_zero]

end KS.Tile.ShellChart
