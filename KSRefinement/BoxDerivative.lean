import KSRefinement.InteriorJacobian

/-!
# Uniform row estimates for differences of the hard Jacobian

One set of constants covers the matrix and the transpose, including
the boundary of the closed coarea patch.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Axial ShellChart Decay Real Trial Block Smooth Finset Metric
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {a : Radii k}
  {B : Links} {C η R L : ℝ} {x w : Source N T k → ℝ}

def HardRows (N T k : ℕ) [NeZero N] [NeZero T] (C : ℝ) (B : Links)
    (x : Source N T k → ℝ) :=
  let A := hardMatrix N T k B x
  DifferentiableAt ℝ (Flat.hard N T k B) x ∧
    ExpRows (coarsePos N T) (finePos N T k) 1 C A ∧
    ExpRows (finePos N T k) (coarsePos N T) 1 C Aᵀ

structure HardControl (a : Radii k) where
  rate : ℝ
  size : ℝ
  slope : ℝ
  pos : 0 < rate
  unit : rate ≤ 1
  chart : rate ≤ a.η
  cost : 0 < size
  nonneg : 0 ≤ slope
  rows : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular a.σ B →
    ∀ x : Source N T k → ℝ, ‖x‖ ≤ a.d → HardRows N T k size B x
  change : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular a.σ B →
    ∀ x w : Source N T k → ℝ, ‖x‖ ≤ a.d → ‖w‖ ≤ a.d →
    ∀ z R, ∀ {η L : ℝ}, 0 ≤ η → η ≤ rate → 0 ≤ L →
    InteriorError (finePos N T k) z R η L (x-w) →
    let H := hardMatrix N T k B x - hardMatrix N T k B w
    InteriorRows (coarsePos N T) z R η (slope*L) H ∧
    InteriorRows (finePos N T k) z R η (slope*L) Hᵀ

theorem hard_control (ha : a.Adequate) : Nonempty (HardControl a) := by
  obtain ⟨b,h⟩ := ha.jacobian 1
  obtain ⟨_,_,h₂⟩ := ha.hard_bound 2
  obtain ⟨V,hV⟩ := cell_profile k
  let θ := min (b.rate/2) (min 1 a.η)
  let C := exp ((1+1)*4) * V.cost 1 * b.size
  let D := exp ((0+1)*4) * V.cost 1
  let E := b.size * V.cost (b.rate/2)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (exp_pos _).le (V.nonneg _)) b.nonneg
  have hD : 0 ≤ D := mul_nonneg (exp_pos _).le (V.nonneg _)
  have hE : 0 ≤ E := mul_nonneg b.nonneg (V.nonneg _)
  have hθ : θ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  refine ⟨⟨θ,C+1,D*E + D*(exp (1*4)*E),lt_min (half_pos b.pos)
    (lt_min zero_lt_one a.positive.1),hθ,(min_le_right ..).trans (min_le_right ..),
    by positivity,by positivity,?_,?_⟩⟩
  · intro N T _ _ B hb x hx
    have hd := (h₂ N T B hb x hx).smooth.differentiableAt (by simp)
    have hv (i j) : |hardMatrix N T k B x i j| ≤ b.size :=
      (Real.norm_eq_abs _).symm.trans_le (((h N T B hb x hx i j).value).trans (b.weight_le ..))
    have hr := hard_band hd
    exact ⟨hd,(hr.rows ((hV N T).1 1 zero_lt_one) b.nonneg hv zero_le_one).mono
      (le_add_of_nonneg_right zero_le_one),
      (hr.transpose.rows ((hV N T).2 1 zero_lt_one) b.nonneg (fun i j => hv j i)
        zero_le_one).mono (le_add_of_nonneg_right zero_le_one)⟩
  intro N T _ _ B hb x w hx hw z R η L hη hl hL hi
  have hf (v : Source N T k → ℝ) (hv : ‖v‖ ≤ a.d) : ContDiffAt ℝ 2 (Flat.hard N T k B) v := by
    simpa using (h₂ N T B hb v hv).smooth
  have hr := (hard_band ((hf x hx).differentiableAt (by norm_num))).sub
    (hard_band ((hf w hw).differentiableAt (by norm_num)))
  have he := hi.jacobian (convex_closedBall 0 a.d) (mem_closedBall_zero_iff.mpr hx)
    (mem_closedBall_zero_iff.mpr hw) (fun v hv => hf _ (mem_closedBall_zero_iff.mp hv))
    (fun v hv => h N T B hb v (mem_closedBall_zero_iff.mp hv)) hL
    ((hV N T).1 _ (half_pos b.pos)) hη (hl.trans (min_le_left ..))
  have hp : 0 ≤ E*L := by positivity
  have ht (i j) := (hr.shift hp hη he i j).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hl.trans hθ) (by norm_num : (0:ℝ) ≤ 4))) hp)
  have hh := hr.interior ((hV N T).1 1 zero_lt_one) hp he
  have hh' := hr.transpose.interior ((hV N T).2 1 zero_lt_one) (mul_nonneg (exp_pos _).le hp) ht
  rw [add_mul,mul_assoc D E L,mul_assoc D _ L,mul_assoc (exp _) E L]
  exact ⟨hh.weaken hη le_rfl le_rfl (le_add_of_nonneg_right (by positivity)),
    hh'.weaken hη le_rfl le_rfl (le_add_of_nonneg_left (by positivity))⟩

theorem HardControl.base (h : HardControl a) (hb : Axial.Regular a.σ B) :
    BaseRows N T k h.size B :=
  h.rows N T B hb 0 (by simpa using a.valid.size.box.pos.le)

end KS.Tile.Box
