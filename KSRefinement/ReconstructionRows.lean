import KSRefinement.ReconstructionEntries

/-!
# Weighted absolute sums of the joint Taylor kernels

One third of the available exponential rate pays for the weight.
Two thirds remain for independent summation of both input axes.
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

def WeightedRows (d : KernelCost) :=
  ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m i, max N T ≤ i → ∀ e : Source N T k,
    (∑ j, exp (d.rate * separation e j) * |Q.firstEntry N T m i e j|) ≤ d.size ∧
    (∑ j, ∑ l, exp (d.rate * spread e j l) * |Q.secondEntry N T m i e j l|) ≤ d.size

theorem weighted_rows (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ d : KernelCost, Q.WeightedRows d := by
  obtain ⟨s,C,a,ht⟩ := Q.taylor_control hA ha
  obtain ⟨b,hb⟩ := Q.truncation_bound hA ha
  let θ := b.rate/6
  let M := max C b.size
  have hθ : 0 < θ := div_pos b.pos (by norm_num)
  have hM : 0 ≤ M := b.nonneg.trans (le_max_right ..)
  obtain ⟨D,hd,h⟩ := input_growth k hθ
  refine ⟨⟨θ,max (M*D) (M*D*D),hθ,by positivity⟩,?_⟩
  intro N T _ _ m i hi e
  let w (j : InputAxis N T k) := exp (-θ * separation e j)
  have hw : ∑ j, w j ≤ D := h N T (finePos N T k e)
  have hw₀ (j) : 0 ≤ w j := (exp_pos _).le
  constructor
  · apply le_trans _ (le_max_left ..)
    apply le_trans _ (mul_le_mul_of_nonneg_left hw hM)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    apply (mul_le_mul_of_nonneg_left (Q.first_entry_bound ht hb hi m e j) (exp_pos _).le).trans
    change exp (θ*separation e j) * (M * exp _) ≤ M * exp (-θ * separation e j)
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hM
    apply exp_le_exp.mpr
    have hj : 0 ≤ separation e j := dist_nonneg
    unfold θ
    nlinarith [mul_nonneg b.pos.le hj]
  apply le_trans _ (le_max_right ..)
  have hd' : M * (∑ j, w j) * (∑ j, w j) ≤ M*D*D :=
    mul_le_mul (mul_le_mul_of_nonneg_left hw hM) hw (sum_nonneg fun j _ => hw₀ j)
      (mul_nonneg hM hd.le)
  apply le_trans _ hd'
  rw [show M * (∑ j, w j) = ∑ j, M * w j from Finset.mul_sum ..,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  apply (mul_le_mul_of_nonneg_left (Q.second_entry_bound ht hb hi m e j l) (exp_pos _).le).trans
  change exp (θ*spread e j l) * (M * exp _) ≤
    M * exp (-θ * separation e j) * exp (-θ * separation e l)
  rw [mul_left_comm,mul_assoc M,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hM
  apply exp_le_exp.mpr
  have h₁ : θ * separation e j ≤ θ * spread e j l :=
    mul_le_mul_of_nonneg_left (le_max_left ..) hθ.le
  have h₂ : θ * separation e l ≤ θ * spread e j l :=
    mul_le_mul_of_nonneg_left (le_max_right ..) hθ.le
  unfold θ at *
  linarith

end KS.Tile.ShellChart
