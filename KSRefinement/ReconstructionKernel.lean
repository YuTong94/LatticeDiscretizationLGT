import KSRefinement.ReconstructionRows

/-!
# Matrix and bilinear expansions in the combined input axes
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
variable {a b : KernelCost} {s C : ℝ}
open Finset

def readInput (p : ChartData N T k) : InputAxis N T k → ℝ :=
  Sum.elim p.1 p.2

theorem input_expansion (p : ChartData N T k) :
    ∑ j, readInput p j • inputUnit j = p := by
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,inputUnit,readInput,Sum.elim_inl,
      Sum.elim_inr,smul_zero,sum_const_zero,add_zero]
    funext l
    simp [Flat.unit,Pi.single_apply]
  simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,inputUnit,readInput,Sum.elim_inl,
    Sum.elim_inr,smul_zero,sum_const_zero,zero_add]
  funext l
  simp [Flat.unit,Pi.single_apply]

theorem first_sum (m i : ℕ) (p : ChartData N T k) (e : Source N T k) :
    Q.linearAngle m i p e =
      ∑ j, readInput p j * Q.firstEntry N T m i e j := by
  unfold linearAngle
  conv_lhs => rw [← input_expansion p]
  simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul,firstEntry]

theorem second_sum (m i : ℕ) (p q : ChartData N T k) (e : Source N T k) :
    Q.secondAngle N T m i p q e =
      ∑ j, ∑ l, readInput p j * (readInput q l * Q.secondEntry N T m i e j l) := by
  conv_lhs => rw [← input_expansion p,← input_expansion q]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,secondEntry]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => mul_left_comm _ _ _

end KS.Tile.ShellChart
