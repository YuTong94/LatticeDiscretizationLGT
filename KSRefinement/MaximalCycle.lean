import KSRefinement.MaximalPower
import KSRefinement.SpatialKernel

/-!
# A moment envelope for an entire periodic row

The use of an average instead of a union over sites keeps the
constants independent of the mesh at fixed smoothing length.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Wilson
variable {N : ℕ} [NeZero N]

def row (k : ℕ) (r : ℝ) (F G : ZMod N → ℝ) :=
  (∑ i, (F i + k/r * (F (i+1) + G i))) / (N:ℝ)

def rowCost (k : ℕ) : ℝ := 2 + 2*k

theorem rowCost_pos (k : ℕ) : 0 < rowCost k := by unfold rowCost; positivity

theorem row_le {F G : ZMod N → ℝ} (hk : 0 < k) (hr : 0 < r)
    (h : ZMod N → ℝ) (hF : ∀ i, |h i|^k ≤ F i)
    (hG : ∀ i, |r * (N * (h (i+1) - h i))|^k ≤ G i) (x : ZMod N) :
    |h x|^k ≤ row k r F G := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ha (i) := power_step hk hr hn.le (h (i+1)) (h i)
  have he := cycle_est (f := fun i => |h i|^k) (g := fun i => k/r *
    (|h (i+1)|^k + |r * (N * (h (i+1) - h i))|^k)) (fun _ => by positivity) ha x
  rw [row,le_div_iff₀ hn,mul_comm]
  exact he.trans (sum_le_sum fun i _ => add_le_add (hF i)
    (mul_le_mul_of_nonneg_left (add_le_add (hF _) (hG _)) (by positivity)))

theorem row_bound {F G : ZMod N → Ω → ℝ} (k : ℕ) (hr : 0 < r) (hr' : r ≤ 2)
    (hF : ∀ i, MeanBound μ (F i) b) (hG : ∀ i, MeanBound μ (G i) b) :
    MeanBound μ (fun x => row k r (fun i => F i x) (fun i => G i x)) (rowCost k / r * b) := by
  have hb := (hF 0).nonneg
  have h := MeanBound.mean (fun i => (hF i).add (((hF (i+1)).add (hG i)).scale
    (show 0 ≤ (k:ℝ)/r by positivity)))
  rw [ZMod.card] at h
  apply h.mono
  rw [rowCost]
  field_simp
  rw [div_le_div_iff_of_pos_right hr]
  linarith only [mul_le_mul_of_nonneg_right hr' hb]

end KS.Maximal
