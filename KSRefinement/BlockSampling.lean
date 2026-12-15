import KSRefinement.LevelInterpolation
import KSRefinement.BlockGauge

/-!
# Restricting a field before and after a block average

The block samples are reached by two within-cell shifts and a
straight walk along the measured link. Only first differences
of the field are needed.
-/
noncomputable section
namespace KS.Block
open Cover (Edge Site Field anchor step)
open Finset Fiber
open scoped Classical
variable {M s : ℕ} {D c : ℝ} {F : Cover.Field}

def StepBound (F : Cover.Field) (D : ℝ) :=
  ∀ a : Edge, ∀ i, |F (Cover.step a.1 i,a.2) - F a| ≤ D

theorem StepBound.nonneg (h : StepBound F D) : 0 ≤ D :=
  (abs_nonneg _).trans (h (0,0) 0)

theorem StepBound.along (h : StepBound F D) (x : Site) (i j : Dir)
    {k : ℕ} (hk : k ≤ s) :
    |F (walk x i k,j) - F (x,j)| ≤ s*D := by
  have he := walk_sum k (fun z => F (z,j)) x i
  rw [← he]
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum (fun (u : Fin k) _ => h (walk x i u.val,j) i)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h.nonneg

theorem StepBound.anchor (h : StepBound F D) (x : Site) (j : Dir) (p : Alias s) :
    |F (x + Cover.anchor p,j) - F (x,j)| ≤ 3*(s*D) := by
  let y := walk x 0 (p 0).val
  let z := walk y 1 (p 1).val
  have he : x + Cover.anchor p = walk z 2 (p 2).val := by
    funext i
    fin_cases i <;> simp [walk,y,z,Cover.anchor,Pi.single_apply]
  rw [he]
  have h₁ := h.along x 0 j (p 0).isLt.le
  have h₂ := h.along y 1 j (p 1).isLt.le
  have h₃ := h.along z 2 j (p 2).isLt.le
  refine (abs_sub_le _ (F (z,j)) _).trans (add_le_add h₃
    ((abs_sub_le _ (F (y,j)) _).trans (add_le_add h₂ h₁)) |>.trans_eq ?_)
  ring

theorem StepBound.sample (h : StepBound F D) (a : Edge) (u : Sample s) :
    |F (Block.sample a u) - F (s • a.1,a.2)| ≤ 7*(s*D) := by
  let x := s • a.1
  let y := x + -Cover.anchor u.2.1
  let z := y + Cover.anchor u.1
  have he : Block.sample a u = (walk z a.2 u.2.2.val,a.2) := by
    rw [Block.sample,offset,walk]
    dsimp [z,y,x]
    congr 1
    abel
  have hh := h.anchor y a.2 u.2.1
  rw [show y + Cover.anchor u.2.1 = x by simp [y],abs_sub_comm] at hh
  rw [he]
  refine (abs_sub_le _ (F (z,a.2)) _).trans ?_
  refine (add_le_add (h.along z a.2 a.2 u.2.2.isLt.le)
    ((abs_sub_le _ (F (y,a.2)) _).trans (add_le_add (h.anchor y a.2 u.1) hh))).trans_eq ?_
  ring

theorem StepBound.average (h : StepBound F D) (hs : 0 < s) (a : Edge) :
    |block s F a - F (s • a.1,a.2)| ≤ 7*(s*D) := by
  have hc (v : ℝ) : mean s (fun _ => v) = v := by
    rw [mean,sum_const,card_univ,sample_card,nsmul_eq_mul,Nat.cast_pow]
    exact mul_div_cancel_left₀ v (by positivity)
  rw [block,← hc (F (s • a.1,a.2)),← mean_sub,← Real.norm_eq_abs]
  exact mean_norm hs (fun u => h.sample a u)

theorem block_prolong (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (hf : Slab.boundedField F) : block s (prolong M s c F) = F := by
  rw [prolong,Modes.angular_units M hs]
  funext a
  rw [← Binary.nested,Nat.mul_comm s M,block_extend hc (mul_pos hM hs) hf]

end KS.Block
