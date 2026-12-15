import KSRefinement.PeriodicMinimum
import KSRefinement.AngularMargin
import KSRefinement.GaussianMatrix

/-!
# The constrained minimum of the actual periodic Gaussian assignment

A field satisfying the raw constraint has the required straight block
up to a gradient. All of its assigned powers agree with those computed
after removing that gradient. Both the minimum and its value therefore
pass to the tree-fixed three-color coordinates.
-/
noncomputable section
namespace KS.Flat
open Cover Torus Finset
open SlabTime (Short power_curl)
open scoped Matrix Classical

variable {M N T k : ℕ} {c : ℝ}

theorem straight_curl (k : ℕ) (B : Cochain) :
    curl (straight^[k] B) = curl (raw^[k] B) := by
  obtain ⟨g,hg⟩ := straight_raw k B
  apply sub_eq_zero.mp
  rw [← curl_rows.minus,hg]
  exact funext (curl_grad g)

variable [NeZero N] [NeZero T] [NeZero M]

theorem gaussUp_value (hc : Short c) (k : ℕ) (A : Bond N T → ℝ) :
    power N T (M*2^k) c (liftGrid A) =
      (2:ℝ)^k * power (N*2^k) (T*2^k) M c (extend (gaussUp M k c A)) := by
  have hm := NeZero.pos M
  have ha := lift_periodic A
  have hp : Periodic (N*2^k) (T*2^k) (extend (gaussUp M k c A)) := lift_periodic _
  rw [power_curl hc hm hp
    (Block.angular_periodic hc.1 hm (by positivity) ha.bounded ha)
    (curl_gaussUp hc.1 hm k A),Modes.angular_action hc ha,Nat.cast_pow,Nat.cast_ofNat]

theorem power_down (hc : Short c) (F : Fine N T k → ℝ) :
    power N T (M*2^k) c (liftGrid (down N T k F)) ≤
      (2:ℝ)^k * power (N*2^k) (T*2^k) M c (extend F) := by
  have hp : Periodic (N*2^k) (T*2^k) (extend F) := lift_periodic _
  have hh := Modes.scale_periodic (Modes.block_periodic hp) ((2^k:ℕ):ℝ)
  have he : straight^[k] (extend F) = ((2^k:ℕ):ℝ) • Block.block (2^k) (extend F) :=
    funext (straight_group k (extend F))
  have hg := straight_curl k (extend F)
  rw [he] at hg
  rw [lift_down,← power_curl hc (NeZero.pos (M*2^k)) hh hp.raw hg]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using Modes.power_projection (M := M) hc hp

theorem gaussUp_minimum (hc : Short c) {A : Bond N T → ℝ} {F : Fine N T k → ℝ}
    (hf : down N T k F = A) :
    power (N*2^k) (T*2^k) M c (extend (gaussUp M k c A)) ≤
      power (N*2^k) (T*2^k) M c (extend F) := by
  have hh := power_down (M := M) hc F
  rw [hf,gaussUp_value hc] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem gaussLift_value (hc : Short c) (k : ℕ) (A : Target N T → ℝ) :
    (∑ i, power N T (M*2^k) c (liftGrid (channel A i))) =
      (2:ℝ)^k * gaussian N T k M c (gaussLift M k c A) := by
  rw [gaussian,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [gaussLift,channel_ch]
  exact gaussUp_value (M := M) hc k (channel A i)

theorem gaussLift_minimum (hc : Short c) {A : Target N T → ℝ} {F : Source N T k → ℝ}
    (hf : constraintMatrix N T k *ᵥ F = A) :
    gaussian N T k M c (gaussLift M k c A) ≤ gaussian N T k M c F := by
  unfold gaussian
  apply sum_le_sum
  intro i _
  rw [gaussLift,channel_ch]
  apply gaussUp_minimum (M := M) hc
  rw [← hf,constraintMatrix,matrix_channel]

theorem gaussLift_quad (hc : Short c) {A : Target N T → ℝ} {F : Source N T k → ℝ}
    (hf : constraintMatrix N T k *ᵥ F = A) :
    Decay.quad (gaussianMatrix N T k M c) (gaussLift M k c A) ≤
      Decay.quad (gaussianMatrix N T k M c) F := by
  rw [gaussian_matrix hc (NeZero.pos M),gaussian_matrix hc (NeZero.pos M)]
  exact mul_le_mul_of_nonneg_left (gaussLift_minimum hc hf) zero_le_two

end KS.Flat
