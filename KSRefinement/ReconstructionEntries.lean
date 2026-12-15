import KSRefinement.ReconstructionBasis
import KSRefinement.ReconstructionDecay

/-!
# Entry estimates in the joint Taylor expansion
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

def firstEntry (N T : ℕ) [NeZero N] [NeZero T] (m i : ℕ)
    (e : Source N T k) (j : InputAxis N T k) :=
  Q.firstAngle N T m i (inputUnit j) e

def secondEntry (N T : ℕ) [NeZero N] [NeZero T] (m i : ℕ)
    (e : Source N T k) (j l : InputAxis N T k) :=
  Q.secondAngle N T m i (inputUnit j) (inputUnit l) e

def separation (e : Source N T k) (j : InputAxis N T k) :=
  dist (finePos N T k e) (inputPos N T k j)

def spread (e : Source N T k) (j l : InputAxis N T k) :=
  max (separation e j) (separation e l)

theorem first_entry_bound (ht : Q.TaylorControl s C a) (hb : Q.TruncationBound b)
    (hi : max N T ≤ i) (m : ℕ) (e : Source N T k) (j : InputAxis N T k) :
    |Q.firstEntry N T m i e j| ≤ max C b.size * exp (-(b.rate/2)*separation e j) := by
  have hd : 0 ≤ separation e j := dist_nonneg
  rw [← Real.norm_eq_abs]
  rcases hd.eq_or_lt with he|he
  · rw [← he,mul_zero,exp_zero,mul_one]
    exact (norm_le_pi_norm _ e).trans (((Q.firstAngle N T m i).le_opNorm (inputUnit j)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (inputUnit_bound j)).trans
        ((ht.jets N T m i).1.trans (le_max_left ..))))
  let R := separation e j/2
  have hr := half_lt_self he
  have hu := (hb N T m i R (half_pos he).le (radius_fits hi
    (le_refl (dist (finePos N T k e) (inputPos N T k j)))) e).1 (inputUnit j)
  have hz : retain k (pairRoot N T k e) R (inputUnit j) = 0 := retain_kills j hr
  rw [hz,map_zero,Pi.zero_apply,sub_zero] at hu
  rw [show -(b.rate/2)*separation e j = -b.rate*R by unfold R; ring]
  exact hu.trans ((mul_le_of_le_one_right (mul_nonneg b.nonneg (exp_pos _).le)
    (inputUnit_bound j)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le))

theorem second_entry_bound (ht : Q.TaylorControl s C a) (hb : Q.TruncationBound b)
    (hi : max N T ≤ i) (m : ℕ) (e : Source N T k) (j l : InputAxis N T k) :
    |Q.secondEntry N T m i e j l| ≤ max C b.size * exp (-(b.rate/2)*spread e j l) := by
  have hd : 0 ≤ spread e j l := le_max_of_le_left dist_nonneg
  rw [← Real.norm_eq_abs]
  rcases hd.eq_or_lt with he|he
  · rw [← he,mul_zero,exp_zero,mul_one]
    let D := Q.secondAngle N T m i
    have h₁ := (D.le_opNorm (inputUnit j)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (inputUnit_bound j))
    have h₂ := ((D (inputUnit j)).le_opNorm (inputUnit l)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (inputUnit_bound l))
    exact (norm_le_pi_norm _ e).trans (h₂.trans (h₁.trans
      ((ht.jets N T m i).2.trans (le_max_left ..))))
  let R := spread e j l/2
  let L := retain k (pairRoot N T k e) R
  have hfit : Box.Fits (i+1) (i+1) R := by
    unfold R spread
    rcases le_total (separation e j) (separation e l) with h|h
    · rw [max_eq_right h]
      exact radius_fits hi (le_refl (dist (finePos N T k e) (inputPos N T k l)))
    rw [max_eq_left h]
    exact radius_fits hi (le_refl (dist (finePos N T k e) (inputPos N T k j)))
  have hu := (hb N T m i R (half_pos he).le hfit e).2 (inputUnit j) (inputUnit l)
  have hz : Q.secondAngle N T m i (L (inputUnit j)) (L (inputUnit l)) = 0 := by
    rcases lt_max_iff.mp (half_lt_self he) with hj|hl
    · rw [show L (inputUnit j) = 0 from retain_kills j hj,map_zero]
      rfl
    rw [show L (inputUnit l) = 0 from retain_kills l hl,map_zero]
  rw [hz,Pi.zero_apply,sub_zero] at hu
  rw [show -(b.rate/2)*spread e j l = -b.rate*R by unfold R; ring]
  have hp := mul_nonneg b.nonneg (exp_pos (-b.rate*R)).le
  exact hu.trans ((mul_le_of_le_one_right (mul_nonneg hp (norm_nonneg _))
    (inputUnit_bound l)).trans ((mul_le_of_le_one_right hp (inputUnit_bound j)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)))

end KS.Tile.ShellChart
