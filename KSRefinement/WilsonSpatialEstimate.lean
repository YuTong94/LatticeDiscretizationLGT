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

/-- The Wilson comparison (H2) at the heat time used in the refinement
proof. A single constant works for all aligned levels and prepared data.
The mismatch is included in `PairData` and has already been absorbed at
the restart, so the remaining mesh power is that of the initial gap. -/
theorem heat_to_loops (p : Model N) (γ : List Rectangle) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ i j : ℕ, j ≤ i → ∀ (f : Data (N*2^i)) (g : Data (N*2^j)) (M : ℝ),
      PairData (stencil (N*2^i)) (stencil (N*2^j)) (2^(i-j)) f g M →
      let δ := mesh (N*2^j)^(1/10:ℝ)
      let K := C*(1+M)
      δ * K^12001 ≤ 1 →
      |p.insertion γ i (links f) - p.insertion γ j (links g)| ≤
        Real.exp (K^1000000) * δ^(17/100:ℝ) := by
  obtain ⟨C,hC,hc⟩ := observation_threshold p γ
  refine ⟨C,hC,?_⟩
  intro i j hi f g M h δ K hm
  have hl := h.fine.nn
  have ho : Observes p γ K := hc K
    (le_mul_of_one_le_right (zero_le_one.trans hC) (le_add_of_nonneg_right hl))
  have ha : M ≤ K := (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) hC)
  have hd : 0 < δ := Real.rpow_pos_of_pos (mesh_pos _) _
  exact (insertion_bound ho hi h ha hm).trans (amplified_absorb ho.controls.scale hd)

theorem spatial_estimate (p : Model N) (γ : List Rectangle) :
    ∃ A c, 0 < c ∧ Comparison p γ (fun n => stencil (N*2^n)) A c := by
  obtain ⟨C,hC,hc⟩ := heat_to_loops p γ
  have hp := zero_lt_one.trans_le hC
  refine ⟨C^1000000,(C^12001)⁻¹,by positivity,?_⟩
  intro i j hi f g L h b d _ hm
  have hb : 0 < b := mesh_pos _
  have hd : 0 < d := Real.rpow_pos_of_pos hb _
  have hh := hc i j hi f g L h (mesh_transfer hC h.fine.nn hd.le hm)
  refine hh.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (rate_budget hb.le hd (norm_nonneg _)) (Real.exp_pos _).le

end KS.SpatialFlow.Local
