import KSRefinement.EquilibriumGauge
import KSRefinement.LoopRoots

/-!
# Orthogonal maps with fixed spatial labels

The finite spaces use the supremum norm for calculus. The pairing
used to contract derivatives is the Euclidean one. An orthogonal
matrix whose nonzero entries preserve a label can be canceled
separately in the partial trace at each label.
-/
noncomputable section
namespace KS.Decay
open Wilson Flat Finset Filter Topology
open scoped Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

structure Rotation (J : Type) [Fintype J] where
  op : (J → ℝ) →L[ℝ] (J → ℝ)
  mass_eq : ∀ x, mass (op x) = mass x

namespace Rotation

variable (R : Rotation J)

omit [DecidableEq J] in
theorem dot (x y : J → ℝ) : R.op x ⬝ᵥ R.op y = x ⬝ᵥ y := by
  simpa only [one_mul] using map_pair R.op 1 (fun v => by rw [R.mass_eq,one_mul]) x y

def mat : Matrix J J ℝ := fun i j => R.op (Flat.unit j) i

theorem mulVec (x : J → ℝ) : R.mat *ᵥ x = R.op x := by
  have he : R.mat = jacobian R.op 0 := by
    ext i j
    rw [jacobian,ContinuousLinearMap.fderiv]
    rfl
  rw [he,jacobian_apply,ContinuousLinearMap.fderiv]

theorem left : R.matᵀ * R.mat = 1 := by
  ext i j
  change R.op (Flat.unit i) ⬝ᵥ R.op (Flat.unit j) = _
  rw [dot]
  simp [Flat.unit,Matrix.one_apply,Pi.single_apply,dotProduct,eq_comm]

theorem right : R.mat * R.matᵀ = 1 := Matrix.mul_eq_one_comm.mp R.left

def Preserves (p : J → ℝ) : Prop :=
  ∀ i j, p i ≠ p j → R.mat i j = 0

theorem contract {p : J → ℝ} (hp : R.Preserves p) (F : J → J → ℝ) :
    ∑ i, p i * (∑ j, R.mat j i * ∑ k, R.mat k i * F j k) =
      ∑ j, p j * F j j := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have he (k : J) : (∑ i, p i * (R.mat j i * (R.mat k i * F j k))) =
      (R.mat * R.matᵀ) j k * (p j * F j k) := by
    rw [Matrix.mul_apply,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_apply]
    by_cases h : p j = p i
    · rw [h]
      ring
    rw [hp j i h]
    ring
  simp_rw [he,R.right,Matrix.one_apply]
  simp

theorem partial_trace {p : J → ℝ} (hp : R.Preserves p) {M N : Matrix J J ℝ}
    (h : N * R.mat = R.mat * M) :
    ∑ i, p i * M i i = ∑ i, p i * N i i := by
  have he : R.matᵀ * (N * R.mat) = M := by
    rw [h,← Matrix.mul_assoc,R.left,Matrix.one_mul]
  rw [← he]
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  refine Eq.trans ?_ (R.contract hp N)
  refine sum_congr rfl fun i _ => congrArg (p i * ·) (sum_congr rfl fun j _ =>
    congrArg (R.mat j i * ·) (sum_congr rfl fun k _ => mul_comm _ _))

variable {I : Type} [Fintype I]

def color (g : I → SU2) : Rotation (Flat.Colored I) := ⟨Flat.spin g,Flat.spin_mass g⟩

theorem color_preserves [DecidableEq I] (g : I → SU2) (p : I → ℝ) :
    (color g).Preserves (fun i => p i.1) := by
  intro i j hij
  have he : i.1 ≠ j.1 := fun h => hij (congrArg p h)
  change Flat.spin g (Flat.unit j) i = 0
  rw [Flat.spin_apply]
  have hz : (fun l => Flat.unit j (i.1,l)) = (0 : Cube.Color) := by
    funext l
    exact Pi.single_eq_of_ne (show (i.1,l) ≠ j from fun h => he (congrArg (fun x : I × Fin 3 => x.1) h : (i.1,l).1 = j.1)) _
  rw [hz]
  exact congrFun ((Cube.transport_linear (g i.1)).map_zero) i.2

end Rotation
end KS.Decay
