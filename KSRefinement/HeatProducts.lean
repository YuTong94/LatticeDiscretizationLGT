import KSRefinement.HeatUniformBands
import KSRefinement.DoubleProduct

/-!
# The mixed moment conditions for the spatial Gaussian readouts

The two heat times can be chosen independently, including zero.
Color separation is the only cancellation condition on the readouts.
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
open Spatial Finset Averaging SpatialHeat Maximal
variable {h : Kernels hA k ρ} {m : ℕ} {η α u b : ℝ} {e : R.Readout j}
variable {f : R.Readout j} {a₁ a₂ : List (R.Plane j)}

def Readout.normal (e : R.Readout j) (hA : A.Regular) (ρ : ℝ) (x : R.Inputs) :=
  e.pick (R.gaussianField hA ρ j x)

theorem Readout.normal_cont (e : R.Readout j) (hA : A.Regular) (ρ : ℝ) :
    Continuous (e.normal hA ρ) :=
  e.pick.continuous.comp (R.gaussianField hA ρ j).continuous

theorem product_matrix (e f : R.Readout j) (hA : A.Regular) (ρ : ℝ)
    (l d w : List (R.Plane j)) (u v : ℝ) (z : R.Plane j) (x : R.Inputs) :
    R.productTest hA ρ e f (matrix (evolve l u)) (matrix (evolve d u))
      (matrix (evolve w v)) z x x =
    evolve w v (mixed l d (e.normal hA ρ) (f.normal hA ρ) u x) z := by
  simp only [productTest,Readout.eval_matrix]
  exact matrix_apply _ (mixed l d (e.normal hA ρ) (f.normal hA ρ) u x) _

def Kernels.mixedCost (h : Kernels hA k ρ) :=
  6 * fiveCost^3 * h.linearNorm^2 * bracketCost

theorem Kernels.mixedCost_nn (h : Kernels hA k ρ) : 0 ≤ h.mixedCost := by
  have := fiveCost_pos
  have := bracketCost_pos
  unfold mixedCost
  positivity

theorem product_cost_eq (h : Kernels hA k ρ) (m : ℕ) (i : Bool)
    {a d : ℕ} (he : a+d = 1 + (if i then 2 else 0))
    (o : ℕ) (U V : ℝ) :
    6*m*productCost h (fiveCost/U^a) (fiveCost/U^d) (fiveCost/V^o) U V =
      Maximal.price (h.mixedCost*m) U V / jump i U / V^o := by
  have hpow : (fiveCost/U^a)*(fiveCost/U^d) = fiveCost^2 / U^(a+d) := by
    rw [div_mul_div_comm,← pow_add,sq]
  rw [productCost,mul_assoc (fiveCost/V^o) (fiveCost/U^a),hpow,he]
  unfold Maximal.price Kernels.mixedCost attenuation jump
  cases i <;> simp only [if_true,Bool.false_eq_true,if_false,div_eq_mul_inv,inv_pow] <;> ring

theorem gaussian_products (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hj : j ≤ R.J) (he : Separated e f) (m : ℕ) :
    Products R.joint (2*m) (e.normal hA ρ) (f.normal hA ρ) (h.mixedCost*m) := by
  refine ⟨mul_nonneg h.mixedCost_nn (Nat.cast_nonneg _),?_⟩
  intro a d ha hd i hi u hu v hv w hw ho z
  have hn : a.length+d.length ≤ 3 := by cases i <;> simp at hi <;> omega
  have hh := bracket_moment h hc hj he (uniform_kernel ha (by omega) hu.1 hu.2)
    (uniform_kernel hd (by omega) hu.1 hu.2) (uniform_kernel hw (by omega) hv.1 hv.2) m z
  simp only [product_matrix,product_cost_eq h m i hi] at hh
  exact hh.root

end KS.Tile.Route
