import KSRefinement.MorseJacobianTransfer

/-!
# Spatial comparison of both logarithms of the Morse Jacobian

The symmetric average and the nonsymmetric remainder use separate
pencil bounds. The comparison is for individual diagonal terms, before
any summation over a coarse cell.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Grid Axial Decay Real Trial Block Box
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L C D : ℝ}
  {v : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

def morseCompareCost (B : Q.ComparisonScale) (C D : ℝ) :=
  let P := pencilCost Q.d.W Q.d.b
  P*C*P/2 + 2*(Q.d.inverse*(D+B.mixed.cost*C*(1+1/2)))*2

theorem morseCompareCost_nonneg (B : Q.ComparisonScale) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    0 ≤ Q.morseCompareCost B C D := by
  have hp : 0 ≤ pencilCost Q.d.W Q.d.b := zero_le_one.trans (le_max_left ..)
  have := Q.d.inverse_pos
  have := B.mixed.nonneg
  unfold morseCompareCost
  positivity

theorem morse_log_transfer (B : Q.ComparisonScale)
    (hu : Q.near U) (hw : Q.near W) (hv : ‖v‖ < Q.innerRadius) (hw' : ‖w‖ < Q.innerRadius)
    (he : 0 ≤ η) (ht : η ≤ B.rate) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hz : Box.Fits N T R) (hy : Box.Fits M P R)
    (ha : Transfers (finePos N T k) (Flat.position z) R η C
      (fineMap k z y hz hy).mat (fineMap k z y hz hy).mat
      (morseMatrix (Q.energy m U) (Q.center m U) v)
      (morseMatrix (Q.energy m W) (Q.center m W) w))
    (hj : Transfers (finePos N T k) (Flat.position z) R η D
      (fineMap k z y hz hy).mat (fineMap k z y hz hy).mat
      (jacobian (Q.forward m U) v) (jacobian (Q.forward m W) w))
    (i : Source N T k) (hi : dist (Flat.position z) (finePos N T k i) ≤ R) :
    |morseLogEntry (Q.energy m U) (Q.center m U) v i -
      morseLogEntry (Q.energy m W) (Q.center m W) w (copyAxis k z y i)| ≤
      Q.morseCompareCost B C D * exp (-η*(R-dist (Flat.position z) (finePos N T k i))) := by
  letI := fineMetric N T k
  letI := fineMetric M P k
  let F := fineMap k z y hz hy
  have hs := Q.root_transfer B.mixed he (ht.trans B.pair) hc hu hw
    (hv.trans Q.inner_buffer) (hw'.trans Q.inner_buffer) ha
  have hp := B.mixed.nonneg
  have h₁ := Q.remainder_transfer hu hw hv hw' he (ht.trans B.root) hd (by positivity) hj hs
  obtain ⟨h₂,h₃⟩ := (Q.center_control hu m).logarithms ((hv.trans Q.inner_lt).trans Q.domain_lt).le
  obtain ⟨h₄,h₅⟩ := (Q.center_control hw m).logarithms ((hw'.trans Q.inner_lt).trans Q.domain_lt).le
  have hA := ha.log h₄ h₂.regular (θ := Q.d.η)
    (fun t ht => h₂.inverse t ht) he (ht.trans B.root) hc
  have := Q.d.inverse_pos
  have hJ := h₁.log h₅ h₃.regular (θ := Q.d.ρ)
    (fun t ht => h₃.inverse t ht) he (ht.trans B.inverse) (by positivity)
  have ha' := F.transfer_entry F hA hi hi
  have hj' := F.transfer_entry F hJ hi hi
  rw [morseLogEntry,morseLogEntry,add_sub_add_comm,← sub_div,morseCompareCost,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ hj')
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ha' zero_le_two

theorem morse_comparison (hA : A.Regular) (ha : Q.R.Adequate) (B : Q.ComparisonScale)
    (he : 0 ≤ η) (ht : η ≤ B.rate) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m : ℕ,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular B.radius (lift U) → Axial.Regular B.radius (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Box.Fits N T R) (hy : Box.Fits M P R),
    Agrees z y R (lift U) (lift W) →
    ∀ (v : Source N T k → ℝ) (w : Source M P k → ℝ),
    ‖v‖ < Q.innerRadius → ‖w‖ < Q.innerRadius →
    InteriorError (finePos N T k) (Flat.position z) R η L
      (v - (fineMap k z y hz hy).mat *ᵥ w) →
    ∀ i, dist (Flat.position z) (finePos N T k i) ≤ R →
    |morseLogEntry (Q.energy m U) (Q.center m U) v i -
      morseLogEntry (Q.energy m W) (Q.center m W) w (copyAxis k z y i)| ≤
      C * exp (-(η/2/2)*(R-dist (Flat.position z) (finePos N T k i))) := by
  obtain ⟨D,hd,hj⟩ := Q.jacobian_transfer hA ha B he ht hl
  obtain ⟨C,hc,hh⟩ := Q.hessian_transfer hA ha B.hard he (ht.trans B.constraint)
    (ht.trans B.interaction) (add_nonneg B.nonneg hl)
  refine ⟨Q.morseCompareCost B (2*C) D,Q.morseCompareCost_nonneg B (by positivity) hd,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hz hy h v w hv hw' hi
  have hU : Q.near U := hu.weaken B.near
  have hW : Q.near W := hw.weaken B.near
  have hx := (B.center N T M P m U W hu hw z y R hz hy h).weaken he ht le_rfl le_rfl
  have hm := Q.average_transfer he hc hh hU hW hz hy h hx
    (hv.trans Q.inner_buffer) (hw'.trans Q.inner_buffer) hi
  have hr := half_le_self (div_nonneg he zero_le_two)
  exact Q.morse_log_transfer B hU hW hv hw' (by positivity)
    (hr.trans ((half_le_self he).trans ht)) (by positivity) hd hz hy
    (hm.weaken (by positivity) hr le_rfl) (hj N T M P m U W hu hw z y R hz hy h v w hv hw' hi)

end KS.Tile.ShellChart
