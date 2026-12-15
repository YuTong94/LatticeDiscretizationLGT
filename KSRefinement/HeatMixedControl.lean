import KSRefinement.HeatControl

/-!
# Product terms containing at least one reconstruction correction
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

variable {f g : SpatialHeat.Field N} {α β A B : ℝ} {l d : List (Vertex N)}

theorem Control.raise (hf : Control f α A) (h : α ≤ β) (h' : β ≤ α+1) :
    Control f β (2*A) := by
  intro l hl hd u hu
  have hp := length_pos N hu.1
  rw [show β+l.length = (β-α)+(α+l.length) by ring,Real.rpow_add hp,mul_assoc]
  exact mul_le_mul (small_weight (sub_nonneg.mpr h) (by linarith : β-α ≤ 1) hu N)
    (hf l hl hd _ hu) (by positivity) zero_le_two

theorem Control.extend {F : SpatialHeat.Field N} (hf : Control f (51/100) A)
    (he : Control (F-f) (3/100) B) : Control F (51/100) (A+2*B) := by
  have hh := hf.add (he.raise (β := 51/100) (by norm_num) (by norm_num))
  rwa [add_sub_cancel] at hh

theorem Control.product_error {F G : SpatialHeat.Field N}
    (hf : Control f (51/100) A) (hg : Control g (51/100) A)
    (he : Control (F-f) (3/100) B) (hk : Control (G-g) (3/100) B)
    (hl : Steps l) (hd : Steps d) (hn : l.length + d.length = 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : 0 ≤ v) :
    length N u^(77/50:ℝ) *
      ‖heat N v (evolve l u F * evolve d u G) - heat N v (evolve l u f * evolve d u g)‖ ≤
      B*(A+2*B) + A*B := by
  have h₁ := he.word_product (hg.extend hk) hl hd hn hu hv
  have h₂ := hf.word_product hk hl hd hn hu hv
  have heq : evolve l u F * evolve d u G - evolve l u f * evolve d u g =
      evolve l u (F-f) * evolve d u G + evolve l u f * evolve d u (G-g) := by
    rw [map_sub,map_sub,sub_mul,mul_sub]
    abel
  rw [show (3/100:ℝ)+51/100+1=77/50 by norm_num] at h₁
  rw [show (51/100:ℝ)+3/100+1=77/50 by norm_num] at h₂
  rw [← map_sub,heq,map_add]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (Real.rpow_nonneg (length_pos N hu.1).le _)).trans ?_
  rw [mul_add]
  exact add_le_add h₁ h₂

end KS.SpatialHeat
