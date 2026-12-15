import KSRefinement.SpatialSemigroup

/-!
# Periodic sums control the maximum

The bounds accept any nonnegative majorant for a signed first
difference. They can be applied to absolute values or powers.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

open Finset

theorem cycle_span {f g : ZMod N → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hd : ∀ i, (N:ℝ) * (f (i+1) - f i) ≤ g i) (x y : ZMod N) :
    (N:ℝ) * (f x - f y) ≤ ∑ i, g i := by
  let j : ℕ → ZMod N := fun a => y + a
  let d := (x-y).val
  have inj : ∀ a ∈ range d, ∀ b ∈ range d, j a = j b → a = b := by
    intro a ha b hb hab
    have ha' : a < N := (mem_range.mp ha).trans (ZMod.val_lt _)
    have hb' : b < N := (mem_range.mp hb).trans (ZMod.val_lt _)
    have he : (a:ZMod N) = (b:ZMod N) := add_left_cancel hab
    rw [← ZMod.val_natCast_of_lt ha',he,ZMod.val_natCast_of_lt hb']
  refine le_trans (b := ∑ i ∈ (range d).image j, g i) ?_
    (sum_le_univ_sum_of_nonneg hg)
  rw [sum_image inj]
  have e := sum_range_sub (fun a => f (j a)) d
  have h0 : j 0 = y := by simp [j]
  have h1 : j d = x := by simp [j,d]
  rw [h0,h1] at e
  rw [← e,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi : j (i+1) = j i + 1 := by simp [j,add_assoc]
  rw [hi]
  exact hd _

theorem cycle_est {f g : ZMod N → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hd : ∀ i, (N:ℝ) * (f (i+1) - f i) ≤ g i) (x : ZMod N) :
    (N:ℝ) * f x ≤ ∑ i, (f i + g i) := by
  have h := sum_le_sum (s := univ) fun y _ => cycle_span hg hd x y
  rw [← mul_sum,sum_sub_distrib,sum_const,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have h' := le_of_mul_le_mul_left h (Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos _))
  rw [sum_add_distrib,add_comm]
  exact sub_le_iff_le_add.mp h'

theorem diff_apply (a : Vertex N) (f : Field N) (x : Vertex N) :
    diff a f x = (N:ℝ) * (f (x+a) - f x) := rfl

theorem torus_est {f g k : Field N} (hg : ∀ i, 0 ≤ g i)
    (hk : ∀ i, 0 ≤ k i) (hd : ∀ i, diff (axis 0) f i ≤ g i)
    (he : ∀ i, diff (axis 1) (f+g) i ≤ k i) (x : Vertex N) :
    (N:ℝ)^2 * f x ≤ ∑ i, (f i + g i + k i) := by
  have h0 (i : ZMod N) : (N:ℝ) * f (i+1,x.2) - N * f (i,x.2) ≤ g (i,x.2) := by
    simpa [diff_apply,axis,mul_sub] using hd (i,x.2)
  have h := cycle_est (f := fun i => f (i,x.2)) (g := fun i => g (i,x.2))
    (fun i => hg _) (fun i => by rw [mul_sub]; exact h0 i) x.1
  rw [sq,mul_assoc,Fintype.sum_prod_type]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => cycle_est (f := fun j => (f+g) (i,j))
    (g := fun j => k (i,j)) (fun _ => hk _) ?_ x.2
  intro j
  simpa [diff_apply,axis] using he (i,j)

end KS.SpatialHeat
