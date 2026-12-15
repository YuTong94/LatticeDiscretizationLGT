import KSRefinement.WilsonWindowStep

/-!
# Iteration of the relative estimate
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Smooth Finset
variable {J K A B C E : ℝ} {f g X : Data N} {U : Config N}
  {x : Vertex N} {i : Fin 2} {a b t : ℝ} {s : Set ℝ}
variable {V W : ℝ → Config N} {R : ℝ → Data N}
variable {H : Framed V (reference W) a b} {L d u r : ℝ} {v : Vertex N}
namespace Window

private theorem width (k : Scale K) (hr : r ≤ (K^12)⁻¹) :
    r ≤ 1 ∧ K^6*r^(1/2:ℝ) ≤ 1 := by
  have hp := k.pos
  refine ⟨hr.trans (inv_le_one_of_one_le₀ (one_le_pow₀ k.one)),?_⟩
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_sq (show 0 ≤ K^6 by positivity),← Real.sqrt_mul
    (sq_nonneg _),Real.sqrt_le_iff]
  rw [← pow_mul,show 6*2 = 12 by norm_num,one_pow]
  exact ⟨zero_le_one,(mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq
    (mul_inv_cancel₀ (by positivity))⟩

variable (h : Window V W K a b)
include h

theorem iterate (hi : ‖gapField H a‖ ≤ E) (hm : mesh N ≤ E) (n : ℕ) (ht : t ∈ Icc a b)
    (hw : (t-a)*K^12 ≤ n) (he : 8^n*E ≤ 1) :
    Remains H t ∧ ‖gapField H t‖ ≤ 8^n*E := by
  have hp := h.scale.pos
  have hk : 0 < K^12 := by positivity
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero,pow_zero,one_mul] at hw he ⊢
    have ht' : t = a := le_antisymm (by
      by_contra! hn
      exact not_lt.mpr hw (mul_pos (sub_pos.mpr hn) hk)) ht.1
    subst t
    refine ⟨?_,hi⟩
    simpa [Remains] using hi.trans he
  | succ n ih =>
    let d := max a (t - (K^12)⁻¹)
    have hd : a ≤ d := le_max_left ..
    have ht' : d ≤ t := max_le ht.1 (sub_le_self _ (by positivity))
    have hw' : (d-a)*K^12 ≤ n := by
      rw [Nat.cast_succ] at hw
      unfold d
      rcases le_total (t - (K^12)⁻¹) a with hh | hh
      · rw [max_eq_left hh,sub_self,zero_mul]
        positivity
      rw [max_eq_right hh,sub_right_comm,sub_mul,inv_mul_cancel₀ hk.ne']
      linarith only [hw]
    rw [pow_succ',mul_assoc] at he ⊢
    obtain ⟨hs,hv⟩ := ih ⟨hd,ht'.trans ht.2⟩ hw' (by linarith only [he])
    obtain ⟨hr,hk'⟩ := width h.scale (r := t-d)
      (sub_le_comm.mp (le_max_right a (t - (K^12)⁻¹)))
    have hn := (mesh_pos _).le.trans hm
    have hL : mesh N ≤ 8*(8^n*E) := hm.trans ((le_mul_of_one_le_left hn
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n := n))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
    have hy := h.segment hd ht.2 hr hk' hs he hL (by gcongr)
    exact ⟨hs.extend hy he,hy.value (right_mem_Icc.mpr ht')⟩

end Window
end KS.SpatialFlow.Local
