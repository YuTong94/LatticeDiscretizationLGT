import KSRefinement.SpatialCoefficients

/-!
# Passing from the history moment tests to the actual heat semigroup

The spatial readout is a continuous linear projection of the
logarithmic field. The row convention agrees with matrix application.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Finset Averaging SpatialHeat KS.Maximal
variable {h : Kernels hA k ρ} {m : ℕ} {η α u b : ℝ} {e : R.Readout j}

abbrev width (R : Route N T n k) (j : ℕ) := N*2^(R.L j).i

def Readout.pick (e : R.Readout j) : R.Conn j →L[ℝ] SpatialHeat.Field (R.width j) :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (e.get y)

omit [NeZero T] in
theorem Readout.eval_matrix (e : R.Readout j) (F : Op (R.width j)) (v : R.Conn j)
    (z : R.Plane j) : e.eval (matrix F) z v = F (e.pick v) z := by
  rw [eval_apply]
  exact matrix_apply F (e.pick v) z

def Readout.Tests (e : R.Readout j) (F : R.Inputs → R.Conn j) (m : ℕ) (α b : ℝ) :=
  ∀ {K : R.Plane j → R.Plane j → ℝ} {U H : ℝ}, Kernel K (R.spacing j) U H →
    ∀ z, R.Moment (fun x => e.eval K z (F x)) m (H*b/U^α)

variable {F : R.Inputs → R.Conn j}

theorem Readout.Tests.heat (h : e.Tests F m α b) :
    HeatBounds R.joint (2*m) (fun x => e.pick (F x)) α (fiveCost*b) := by
  intro u hu v hv hv' z
  have he := h (uniform_kernel hv hv' hu.1 hu.2) z
  simp only [eval_matrix] at he
  have hq (U : ℝ) : fiveCost / U^v.length * b / U^α = fiveCost*b / U^α / U^v.length :=
    by rw [div_mul_eq_mul_div,div_right_comm]
  rw [hq] at he
  exact he.root

def Readout.maximum (e : R.Readout j) (F : R.Inputs → R.Conn j)
    (v : List (R.Plane j)) (α : ℝ) :=
  heatMax v (α+v.length+1/100) (fun x => e.pick (F x))

theorem Readout.Tests.maximum (h : e.Tests F m α b) (hm : 300 ≤ m) (hc : Continuous F)
    (ha : 0 ≤ α) (ha' : α ≤ 1) {v : List (R.Plane j)} (hv : SpatialHeat.Steps v) (hd : v.length ≤ 1) :
    R.Moment (e.maximum F v α) m (4096*(fiveCost*b)) := by
  have hh := h.heat
  exact Moment.of_budget (mul_nonneg (by norm_num) hh.cost)
    (hh.moment hm le_rfl (by norm_num) (e.pick.continuous.comp hc) ha ha' hv hd)

omit [NeZero T] in
theorem Readout.maximum_continuous (e : R.Readout j) (hc : Continuous F)
    (ha : 0 ≤ α) (v : List (R.Plane j)) : Continuous (e.maximum F v α) :=
  heatMax_continuous v (by positivity) (e.pick.continuous.comp hc)

omit [NeZero T] in
theorem Readout.maximum_le (e : R.Readout j) (F : R.Inputs → R.Conn j)
    (ha : 0 ≤ α) (v : List (R.Plane j)) (hu : u ∈ Set.Icc (0:ℝ) 1) (x : R.Inputs) :
    length (R.width j) u ^ (α+v.length+1/100) * ‖evolve v u (e.pick (F x))‖ ≤
      e.maximum F v α x :=
  heatMax_dominates (fun x => e.pick (F x)) v (by positivity) hu x

end KS.Tile.Route
