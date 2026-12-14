import KSRefinement.AnchorBlock

/-!
# Nonvanishing of the actual quaternion denominators

A tree gauge at the selected anchor controls the 27 words without
requiring that every link of the input field be near the identity.
-/
noncomputable section
namespace KS
open Wilson Axial Cover

theorem Block.total_gauge (g h : SU2) (v : Block.Words) :
    Block.total (fun e => g * v e * h⁻¹) =
      (g : Quaternion ℝ) * Block.total v * (h⁻¹ : SU2) := by
  unfold Block.total
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_smul_comm,smul_mul_assoc]
  rfl

namespace Binary
variable {δ : ℝ} {U : Links}

theorem total_regular (h : Axial.Regular δ U) (hd : 0 ≤ δ) (hs : 48*δ < 1) (e : Edge) :
    Block.total (words U e) ≠ 0 := by
  let z := 2 • e.1
  let g := treeFrame z U
  let V := Axial.gauge g U
  have hv : Small (2*(3:ℕ)*δ) (cut z 3 V) :=
    cut_small (U := U) (z := z) (r := 3) (fun _ _ => h _) hd
  have he : words V e = words (cut z 3 V) e :=
    funext fun b => cut_eq (words_reach e b) V
  have hn : Block.total (words V e) ≠ 0 := by
    rw [he]
    exact Block.total_ne (hv.words e) (by push_cast; linarith)
  have hh : words V e =
      fun b => pull g e.1 * words U e b * (pull g (step e.1 e.2))⁻¹ :=
    funext (words_gauge g U e)
  intro hz
  apply hn
  rw [hh,Block.total_gauge,hz,mul_zero,zero_mul]

theorem total_group (k : ℕ) (h : Axial.Regular δ U) (hd : 0 ≤ δ)
    (hs : 48*(640^k*δ) < 1) (j : ℕ) (hj : j ≤ k) (e : Edge) :
    Block.total (words (raw^[j] U) e) ≠ 0 := by
  apply total_regular (grouped_regular h hd j) (by positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 640) hj) hd)
    (by norm_num)) hs

end Binary
end KS
