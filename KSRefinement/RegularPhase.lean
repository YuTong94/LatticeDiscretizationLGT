import KSRefinement.Phase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Specialization to the regularity threshold of §4

At spacing h the input curvature is bounded at spacing s h. The choice
of the coarsest admissible level is uniform in the microscopic cutoff,
in the number of steps down to this grid, and even in the choice of the
regularity exponent in the indicated interval.
-/

noncomputable section
namespace KS.Decay
open Filter Topology Real

theorem regular_threshold {a₀ G s K B ρ ε : ℝ}
    (ha₀ : 0 < a₀) (hG : 0 < G) (hs : 0 < s) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ e : ℝ, e ≤ 1/100 → ∀ δ : ℝ,
      δ ≤ K * (G * s * (a₀ / 2^n)) ^ (1/2-e) → δ ≤ ρ ∧ B*δ ≤ ε := by
  let t := fun n : ℕ => G * s * (a₀ / 2^n)
  have ht : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul a₀
    simpa only [t, inv_pow, div_eq_mul_inv, mul_zero] using h.const_mul (G*s)
  have hδ : Tendsto (fun n => K * (t n) ^ (49/100:ℝ)) atTop (𝓝 0) := by
    simpa only [zero_rpow (by norm_num : (49/100:ℝ) ≠ 0), mul_zero] using
      (ht.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 49/100))).const_mul K
  have hBδ : Tendsto (fun n => B * (K * (t n) ^ (49/100:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul B
  apply eventually_atTop.mp
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one), hδ.eventually (ge_mem_nhds hρ),
    hBδ.eventually (ge_mem_nhds hε)] with n h₁ h₂ h₃
  intro e he δ hd
  have h : δ ≤ K * (t n) ^ (49/100 : ℝ) := hd.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge (by positivity) h₁ (by linarith)) hK)
  exact ⟨h.trans h₂, (mul_le_mul_of_nonneg_left h hB).trans h₃⟩

/-- The scale index n and the blocking depth j vary independently.
The side counts can in particular be those of the lattice at level n. -/
theorem regular_refinements {ι : Type} (J : KS.JetData ι)
    (L : Type) [Fintype L] [DecidableEq L] {γ A B μ a a₀ G s K D : ℝ}
    (hγ : 0 < γ) (hA : 0 < A) (hB : 0 < B) (hμ : 0 < μ)
    (ha : 0 ≤ a) (b p : ℕ) (ha₀ : 0 < a₀) (hG : 0 < G) (hs : 0 < s)
    (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ (M η V W r : ℝ) (n₀ : ℕ), 0 < M ∧ 0 < η ∧ η ≤ μ/2 ∧ 0 < V ∧ 0 < W ∧ 0 < r ∧
      ∀ n ≥ n₀, ∀ (e : ℝ), e ≤ 1/100 →
      ∀ (i : ι) (j : ℕ) (nx ny nt : ℕ) [NeZero nx] [NeZero ny] [NeZero nt]
        (C δ : ℝ) (d : Phase (TorusIndex nx ny nt L) γ A B μ C M δ r p),
        C ≤ a * (1 + J.size i j)^b → 0 ≤ δ →
        δ ≤ K * (G * s * (a₀ / 2^n)) ^ (1/2-e) → ‖d.F 0‖ ≤ D * δ →
        d.Solved η V (flatGap γ A B / 4) W := by
  obtain ⟨M,ρ,η,V,W,r,ε,hM,hρ,hη,hη',hV,hW,hr,_,hε,solve⟩ :=
    uniform_phase J L hγ hA hB hμ ha b p
  obtain ⟨n₀,h⟩ := regular_threshold ha₀ hG hs hK hD hρ hε
  refine ⟨M,η,V,W,r,n₀,hM,hη,hη',hV,hW,hr,?_⟩
  intro n hn e he i j nx ny nt _ _ _ C δ d hc hδ hδ' hF
  obtain ⟨h₁,h₂⟩ := h n hn e he δ hδ'
  exact solve i j nx ny nt C δ d hc hδ h₁ (hF.trans h₂)

end KS.Decay
