import KSRefinement.DriftStability
import KSRefinement.RouteDuhamel

/-!
# Uniform choice of constants in the small-field induction

The induction constant B is chosen first using only the initial
condition and the linear draw. This leaves the initial inverse
spacing free to absorb costs that grow polynomially with B.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}

open ScalePair
variable {d : ℝ} {u : R.Fields}

/-- D is the cost of the initial representative, L the coupling cost. -/
structure Budget (hA : A.Regular) (k : ℕ) (ρ L D : ℝ) where
  s : ℝ
  C : ℝ
  μ : ℝ
  B : ℝ
  control : StepControl hA k s C μ
  positive : 0 < ρ
  cost : 0 ≤ L
  one : 1 ≤ B
  start : interpCost S * D + 1 ≤ B
  draw : interpCost S * (C * √ρ) ≤ B * (1-shrink)

theorem budget_exists (hA : A.Regular) (hr : 0 < ρ) (hl : 0 ≤ L) (D : ℝ) :
    Nonempty (Budget hA S.k ρ L D) := by
  obtain ⟨s,a,_,_,ha⟩ := grouped_adjustment hA
  let b := interpCost S * D + 1
  let f := interpCost S * (a.size * √ρ)
  refine ⟨⟨s,a.size,a.rate,max (max 1 b) (f/(1-shrink)),fun i hi => (ha i hi).1,hr,hl,
    (le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..),?_⟩⟩
  exact (div_le_iff₀ (sub_pos.mpr shrink_lt)).mp (le_max_right ..)

namespace Budget
variable (b : Budget hA k ρ L D)

def input := inputCost k b.B L ρ
def loss (N : ℕ) := interpCost S * driftCost N k b.C b.μ b.input
def residual (N : ℕ) := residualCost N k b.C b.μ b.input

theorem nonneg : 0 ≤ b.B := zero_le_one.trans b.one
theorem input_nonneg : 0 ≤ b.input := inputCost_nonneg k b.nonneg b.cost b.positive
theorem residual_nonneg (N : ℕ) : 0 ≤ b.residual N :=
  residualCost_nonneg N k _ b.control.nonneg b.input_nonneg

structure Ready (R : Route N T n k) : Prop where
  chart : 2*b.input/min b.s 1 < R.limit R.J
  absorb : b.loss N ≤ (1-shrink) * R.limit R.J

def threshold (N : ℕ) (d : ℝ) :=
  200 * (max (max (2*b.input/min b.s 1) (b.loss N / (1-shrink)))
    (2*parentCost k b.B/(d/3)))

omit [NeZero T] in
theorem ready (h : b.threshold N d ≤ R.final) :
    b.Ready R ∧ 2*parentCost k b.B/(d/3) < R.limit R.J := by
  have hh : max (max (2*b.input/min b.s 1) (b.loss N / (1-shrink)))
      (2*parentCost k b.B/(d/3)) < R.limit R.J := by
    rw [limit_exp]
    apply lt_of_le_of_lt _ ((lt_add_one _).trans_le (Real.add_one_le_exp _))
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 200),mul_comm]
    exact h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hh
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
  exact ⟨⟨h₃,by rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr shrink_lt)).mp h₄.le⟩,h₂⟩

end Budget
end KS.Tile.Route
