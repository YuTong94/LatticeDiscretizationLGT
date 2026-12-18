import KSRefinement.AdjustedLinear
import KSRefinement.ReconstructionRows

/-!
# Weighted rows after inserting the tree zeros

The tail of a free bond keeps its parent cell. This costs nothing
in either rate or multiplicity.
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
open Finset
variable {b : KernelCost} {z : Center N T}

def axisWeight (μ : ℝ) (z : Center N T) (j : InputAxis N T k) :=
  exp (μ * dist z (inputPos N T k j))

def pairWeight (μ : ℝ) (z : Center N T) (j l : InputAxis N T k) :=
  exp (μ * max (dist z (inputPos N T k j)) (dist z (inputPos N T k l)))

def outPos (N T k : ℕ) (e : OutputBond N T k) :=
  anchorPos N T k (site e.1)

omit [NeZero N] [NeZero T] in
theorem axisWeight_nonneg (μ : ℝ) (z : Center N T) (j : InputAxis N T k) :
    0 ≤ axisWeight μ z j := (exp_pos _).le

omit [NeZero N] [NeZero T] in
theorem pairWeight_le (hμ : 0 ≤ μ) (z : Center N T) (j l : InputAxis N T k) :
    pairWeight μ z j l ≤ axisWeight μ z j * axisWeight μ z l := by
  rw [pairWeight,axisWeight,axisWeight,← exp_add,← mul_add]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)) hμ)

theorem fullAngles_cases (e : Output N T k) :
    (∀ v, fullAngles N T k v e = 0) ∨
    ∃ f : Source N T k, finePos N T k f = outPos N T k e.1 ∧
      ∀ v, fullAngles N T k v e = v f := by
  have h (v : Source N T k → ℝ) :
      fullAngles N T k v e = includeFree (channel v e.2) e.1 := by
    change array v (site e.1.1,e.1.2) e.2 = _
    rw [array_eq,Flat.extend,liftGrid,project_site]
  by_cases ht : isTree (2^k) e.1
  · left; intro v; rw [h,includeFree,dite_eq_left ht]
  right
  refine ⟨(⟨e.1,ht⟩,e.2),rfl,fun v => ?_⟩
  rw [h,includeFree,dite_eq_right ht]
  rfl

theorem WeightedRows.inserted {Q : ShellChart A k} (hw : Q.WeightedRows a)
    (hμ : μ ≤ a.rate) (m : ℕ) (e : Output N T k) :
    (∑ j, axisWeight μ (outPos N T k e.1) j * |Q.fullFirst N T m (inputUnit j) e|) ≤ a.size ∧
    (∑ j, ∑ l, pairWeight μ (outPos N T k e.1) j l *
      |Q.fullSecond N T m (inputUnit j) (inputUnit l) e|) ≤ a.size := by
  have h₁ (j) : Q.fullFirst N T m (inputUnit j) e =
      fullAngles N T k (Q.firstAngle N T m (commonCube N T) (inputUnit j)) e := rfl
  have h₂ (j l) : Q.fullSecond N T m (inputUnit j) (inputUnit l) e =
      fullAngles N T k (Q.secondAngle N T m (commonCube N T) (inputUnit j) (inputUnit l)) e := rfl
  rcases fullAngles_cases e with h|⟨f,hf,h⟩
  · simp only [h₁,h₂,h,abs_zero,mul_zero,sum_const_zero,and_self]
    exact a.nonneg
  obtain ⟨u,v⟩ := hw N T m _ (commonCube_spec N T).2.2 f
  simp only [h₁,h₂,h,← hf]
  constructor
  · exact le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ dist_nonneg)) (abs_nonneg _)) u
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun l _ => ?_) v
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ
    (le_max_of_le_left dist_nonneg))) (abs_nonneg _)

end KS.Tile.ShellChart
