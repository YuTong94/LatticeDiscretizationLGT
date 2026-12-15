import KSRefinement.SpatialOverlap
import KSRefinement.HeatExponential

/-!
# Heat rows with an exponential weight and a squared norm bound
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U a C H : ℝ}

def weightedRow (F : Op N) (U : ℝ) (x y : Vertex N) :=
  |matrix F x y| * exp (separation x y / (4*U))

theorem weightedRow_nonneg (F : Op N) (U : ℝ) (x y : Vertex N) :
    0 ≤ weightedRow F U x y :=
  mul_nonneg (abs_nonneg _) (exp_pos _).le

theorem weighted_mass {F : Op N} (hu : 0 < U) (hh : 0 ≤ H)
    (he : ∀ y, |matrix F x y| ≤ H * (mesh N / U)^2)
    (hr : ∑ y, |matrix F x y| * exp (separation x y / (2*U)) ≤ H) :
    RowMass (weightedRow F U x) U H := by
  refine ⟨weightedRow_nonneg F U x,?_,?_⟩
  · apply le_trans _ hr
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg _)
    exact div_le_div_of_nonneg_left (separation_nonneg ..) (by positivity) (by linarith)
  have ht := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ H * (mesh N / U)^2)
  rw [show H^2 * (mesh N / U)^2 = H * (mesh N / U)^2 * H by ring]
  refine le_trans ?_ ht
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [weightedRow,mul_pow,sq (exp _),← exp_add,
    show separation x y / (4*U) + separation x y / (4*U) =
      separation x y / (2*U) by field_simp; ring,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (he y) (by positivity)

def rowCost (j : ℕ) := weightedCost + kernelCost j

theorem rowCost_pos (j : ℕ) : 0 < rowCost j := add_pos weightedCost_pos (kernelCost_pos j)

theorem heat_mass {l : List (Vertex N)} (hl : Steps l) (hd : l.length ≤ 1)
    (hu : 0 ≤ u) (ht : u ≤ 1) (x : Vertex N) :
    RowMass (weightedRow (word l * heat N u) (length N u) x)
      (length N u) (rowCost l.length / length N u ^ l.length) := by
  have hU := length_pos N hu
  have h := rowCost_pos l.length
  refine weighted_mass hU (by positivity) (fun y => ?_) ?_
  · exact ((heat_kernel hl hu ht).entry x y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left weightedCost_pos.le)
        (by positivity)) (sq_nonneg _))
  exact (exponential_row hl hd hu x).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (kernelCost_pos _).le) (by positivity))

end KS.SpatialHeat
