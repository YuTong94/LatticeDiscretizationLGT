import KSRefinement.WilsonInsertionBound

/-!
# The deterministic spatial estimate for the Wilson stencil
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube Set FlowTransfer
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N i j : ℕ} [NeZero N] {p : Model N} {γ : List Rectangle}
variable {K A L B E t δ : ℝ} {r : Rectangle}
variable {U : Config (N*2^i)} {V : Config (N*2^j)}
variable {f : Data (N*2^i)} {g : Data (N*2^j)}

theorem mesh_transfer (hB : 1 ≤ B) (hl : 0 ≤ L) (hd : 0 ≤ δ)
    (hm : δ * (1+L)^1000000 ≤ (B^12001)⁻¹) :
    δ * (B*(1+L))^12001 ≤ 1 := by
  have hp := zero_lt_one.trans_le hB
  rw [← one_div,le_div_iff₀ (by positivity)] at hm
  rw [mul_pow,mul_comm (B^12001),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right hl) (by decide : 12001 ≤ 1000000))
    hd) (by positivity)).trans hm

theorem rate_budget (hB : 0 ≤ B) (hd : 0 < δ) (he : 0 ≤ E) :
    δ^(17/100:ℝ) ≤ budget B δ E := by
  unfold budget
  exact (le_add_of_nonneg_left he).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem spatial_estimate (p : Model N) (γ : List Rectangle) :
    ∃ A c, 0 < c ∧ Comparison p γ (fun n => stencil (N*2^n)) A c := by
  obtain ⟨C,hC,hc⟩ := observation_threshold p γ
  have hp := zero_lt_one.trans_le hC
  refine ⟨C^1000000,(C^12001)⁻¹,by positivity,?_⟩
  intro i j hi f g L h b d _ hm
  have hl := h.fine.nn
  let K := C*(1+L)
  have ho : Observes p γ K := hc K (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right hl))
  have ha : L ≤ K := (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) hC)
  have hb : 0 < b := mesh_pos _
  have hd : 0 < d := Real.rpow_pos_of_pos hb _
  have hh := insertion_bound ho hi h ha (mesh_transfer hC hl hd.le hm)
  refine (hh.trans (amplified_absorb ho.controls.scale hd)).trans ?_
  unfold K
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (rate_budget hb.le hd (norm_nonneg _)) (Real.exp_pos _).le

end KS.SpatialFlow.Local
