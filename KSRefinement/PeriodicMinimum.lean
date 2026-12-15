import KSRefinement.MeshProduct
import KSRefinement.CompleteAliases

/-!
# The periodic Gaussian constrained minimum

The saddle estimate applies to each alias family of every real
competitor. The microscopic minimum and the intermediate one have
different normalizations, accounted for by a single factor s.
-/
noncomputable section
namespace KS.Modes
open Cover (Field)
open SlabTime (Short micro extend_periodic power_scale)
open Block (angular block)
open Finset

variable {N T M s : ℕ} [NeZero N] [NeZero T] [NeZero M] {c : ℝ} {A B F : Field}

theorem micro_minimum (hc : Short c) (ha : Flat.Periodic N T A)
    (hb : Flat.Periodic (N*M) (T*M) B) (he : block M B = A) :
    micro (N*M) (T*M) c (Slab.extend M c A) ≤ micro (N*M) (T*M) c B := by
  have hv := expansion N T ha
  have hm := NeZero.pos M
  have hx := hv.solution hc.1 hm
  have hy := full_expansion hb
  rw [hx.micro_action hc (extend_periodic hm c ha),hy.micro_action hc hb]
  exact mul_le_mul_of_nonneg_left
    (action_minimum hc.1 (fun _ => rfl) (hy.constraint hv he)) (Nat.cast_nonneg _)

variable [NeZero s]

theorem intermediate_minimum (hc : Short c) (ha : Flat.Periodic N T A)
    (hf : Flat.Periodic (N*s) (T*s) F) (he : block s F = A) :
    Flat.power (N*s) (T*s) M c ((s:ℝ) • angular M s c A) ≤
      Flat.power (N*s) (T*s) M c F := by
  rw [intermediate_action hc ha (expansion N T ha),product_action hc hf]
  exact div_le_div_of_nonneg_right (micro_minimum hc ha
    (product_periodic (NeZero.pos M) c hf) ((compose hc.1 (NeZero.pos M) hf.bounded).trans he))
    (Nat.cast_nonneg _)

theorem angular_action (hc : Short c) (ha : Flat.Periodic N T A) :
    Flat.power N T (M*s) c A = (s:ℝ) * Flat.power (N*s) (T*s) M c (angular M s c A) := by
  have hm := NeZero.pos M
  have hs := NeZero.pos s
  have hh := intermediate_action (M := M) (s := s) hc ha (expansion N T ha)
  rw [power_scale hc hm (Block.angular_periodic hc.1 hm hs ha.bounded ha)] at hh
  rw [SlabTime.normalized hc ha,Nat.cast_mul]
  have hs' : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hm' : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [eq_div_iff hm'] at hh
  rw [← hh]
  field_simp
  ring

theorem angular_minimum (hc : Short c) (ha : Flat.Periodic N T A)
    (hf : Flat.Periodic (N*s) (T*s) F) (he : (s:ℝ) • block s F = A) :
    Flat.power (N*s) (T*s) M c (angular M s c A) ≤ Flat.power (N*s) (T*s) M c F := by
  have hm := NeZero.pos M
  have hs := NeZero.pos s
  have hh := intermediate_minimum (M := M) hc ha (scale_periodic hf (s:ℝ))
    ((block_scale s _ F).trans he)
  rw [power_scale hc hm (Block.angular_periodic hc.1 hm hs ha.bounded ha),
    power_scale hc hm hf] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem power_projection (hc : Short c) (hf : Flat.Periodic (N*s) (T*s) F) :
    Flat.power N T (M*s) c ((s:ℝ) • block s F) ≤
      (s:ℝ) * Flat.power (N*s) (T*s) M c F := by
  have ha := scale_periodic (block_periodic hf) (s:ℝ)
  rw [angular_action hc ha]
  exact mul_le_mul_of_nonneg_left (angular_minimum hc ha hf rfl) (Nat.cast_nonneg _)

end KS.Modes
