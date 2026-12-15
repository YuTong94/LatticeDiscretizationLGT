import KSRefinement.AdjustedControl
import KSRefinement.ReconstructionCentering

/-!
# Color rotations of the two endpoint gauges and the linear triple

Each scalar row acts in exactly the same way on the three colors.
This also applies to the averaged lift on any product of meshes.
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

def rowColor {I : Type} (f : (I → ℝ) → ℝ) (v : Colored I → ℝ) : Color :=
  fun d => f (channel v d)

theorem rowColor_spin {I : Type} [Fintype I] {f : (I → ℝ) → ℝ}
    (h : Form I f) (b : SU2) (v : Colored I → ℝ) :
    rowColor f (Flat.spin (fun _ => b) v) = Cube.transport b (rowColor f v) := by
  induction h with
  | zero => exact (map_zero (transportL b)).symm
  | read i => rfl
  | @add f g _ _ hf hg =>
    let w := Flat.spin (fun _ => b) v
    change rowColor f w + rowColor g w = transportL b (rowColor f v + rowColor g v)
    rw [map_add,hf,hg]
    rfl
  | @mul c f _ hf =>
    let w := Flat.spin (fun _ => b) v
    change c • rowColor f w = transportL b (c • rowColor f v)
    rw [map_smul,hf]
    rfl

theorem scalar_angular_form {M s : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (hs : 0 < s) :
    Rows (fun v : Bond N T → ℝ => Block.angular M s c (liftGrid v)) := by
  intro e
  exact ((angular_form (N := N) (T := T) hc hM hs 0) e).plug
    (u := fun v : Bond N T → ℝ => fun i : Target N T => v i.1) fun i => Form.read i.1

theorem linearGauge_spin {M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (k : ℕ)
    (b : SU2) (v : Target N T → ℝ) (x : Site) :
    linearGauge M k c (Flat.spin (fun _ => b) v) x =
      Cube.transport b (linearGauge M k c v x) :=
  rowColor_spin ((liftPotential_rows k x).plug
    (scalar_angular_form hc hM (by positivity))) b v

theorem fullAngles_spin (b : SU2) (v : Source N T k → ℝ) :
    fullAngles N T k (constantSpin N T k b v) =
      Flat.spin (fun _ => b) (fullAngles N T k v) := by
  have hg : Period N T (fun _ => b) := fun _ _ _ => rfl
  funext e
  change array (Flat.spin (fineFrame N T k (fun _ => b)) v) (site e.1.1,e.1.2) e.2 = _
  rw [array_spin hg]
  rfl

theorem full_spin (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m)) (b : SU2) :
    (∀ p, Q.fullFirst N T m (dataSpin N T k b p) =
      Flat.spin (fun _ => b) (Q.fullFirst N T m p)) ∧
    (∀ p q, Q.fullSecond N T m (dataSpin N T k b p) (dataSpin N T k b q) =
      Flat.spin (fun _ => b) (Q.fullSecond N T m p q)) := by
  obtain ⟨h₁,h₂⟩ := Q.taylor_spin (N := N) (T := T) hA ha hc b (commonCube N T)
  constructor
  · intro p
    change fullAngles N T k (Q.firstAngle N T m (commonCube N T) (dataSpin N T k b p)) = _
    rw [h₁,fullAngles_spin]
    rfl
  intro p q
  change fullAngles N T k (Q.secondAngle N T m (commonCube N T) (dataSpin N T k b p) (dataSpin N T k b q)) = _
  rw [h₂,fullAngles_spin]
  rfl

theorem firstTriple_spin (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m)) (b : SU2) (p : ChartData N T k)
    (e : OutputBond N T k) :
    Q.firstTriple N T m e (dataSpin N T k b p) = tripleSpin b (Q.firstTriple N T m e p) := by
  have he : (dataSpin N T k b p).1 = Flat.spin (fun _ => b) p.1 := rfl
  rw [Q.firstTriple_apply,Q.firstTriple_apply,he,(Q.full_spin hA ha hc b).1,tripleSpin_apply]
  simp only [edgeTriple,linearGauge_spin S.short.1 (by positivity : 0 < (2:ℕ)^m)]
  rfl

end KS.Tile.ShellChart
