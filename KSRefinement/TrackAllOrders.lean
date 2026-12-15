import KSRefinement.TrackUniform

/-!
# Uniform physical transport data through any fixed order

The gradient, last Laplacian and oscillation bounds needed in the heat equation
hold for a common link box and every torus. The per-link bound can depend on J.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Set Cube Hamiltonian Hamiltonian.Poly
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {J : ℕ} {c d s C : ℝ} {U W : Config N}

private theorem point_at_order (hc : 1 ≤ C)
    (h : ∀ k ≤ J, Columns (normalized (N := N) k) C)
    (hp : Interior U W s) (hs : 0 < s) :
    WKB.Pointwise ((fields U).action U s) (fun k => (fields U).coeff U k s) W J (8*C) s := by
  refine ⟨fun e j => (hp.action_bound hs e j).trans
    (div_le_div_of_nonneg_right (by linarith only [hc]) hs.le),fun k hk e j => ?_,fun e j => ?_⟩
  · rw [hp.first,abs_mul,abs_of_pos (pow_pos hs _),mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((physical_first (h k hk hp.core e) j).trans (by linarith only [hc])) (pow_pos hs _).le
  rw [hp.second,abs_mul,abs_of_pos (pow_pos hs _),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (physical_second hp.safe.domain (h J le_rfl hp.core e) j) (pow_pos hs _).le

private theorem osc_at_order (hc : 1 ≤ C) (h₀ : Columns (phaseCorrection (N := N)) C)
    (h : ∀ k ≤ J, Columns (normalized (N := N) k) C)
    (U : Config N) (hd : d ≤ radius) (ht : c ≤ radius) (hs : s ∈ Ioo 0 c) :
    (fields U).Oscillation U J (8*C) d s := by
  intro W hw e V hv
  have hp := Interior.of_le hd ht hw hs
  have hq := Interior.of_le hd ht hv hs
  have hC : C ≤ 8*C := by linarith only [hc]
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hp.correction_eq,hq.correction_eq]
    exact (h₀.take correction_good hp e V hq).trans hC
  rw [hp.coeff_eq,hq.coeff_eq,Path.coeff,Path.coeff,← mul_sub,abs_mul,abs_of_pos (pow_pos hs.1 _),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (((h k hk).take (normalized_good _) hp e V hq).trans hC) (pow_pos hs.1 _).le

/-- The chart width precedes the truncation order, and every quantitative
constant in this test precedes the period and both endpoints. -/
theorem uniform_all_orders : ∃ d : ℝ, LinkBox d ∧ ∀ J : ℕ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ (N : ℕ) [NeZero N] (U : Config N) (c : ℝ), c ≤ radius →
      (fields U).Bounds U J D d c (phaseSlope U) (coeffSlope U) := by
  obtain ⟨d,hd,hw⟩ := small_box
  obtain ⟨A,ha,hA⟩ := correction_columns
  refine ⟨d,hw,fun J => ?_⟩
  obtain ⟨B,_,hB⟩ := normalized_finite J
  have hc : 1 ≤ max A B := ha.trans (le_max_left ..)
  refine ⟨8 * max A B,by linarith only [hc],?_⟩
  intro N _ U c ht
  have h₀ : Columns (phaseCorrection (N := N)) (max A B) :=
    fun _ hp e => (hA N hp e).mono (le_max_left ..)
  have h : ∀ k ≤ J, Columns (normalized (N := N) k) (max A B) :=
    fun k hk _ hp e => (hB N k hk hp e).mono (le_max_right ..)
  exact ⟨admissible U J,fun _ hs _ hw => (Interior.of_le hd ht hw hs).transport hs.1 J,
    fun _ hs _ hw => point_at_order hc h (Interior.of_le hd ht hw hs) hs.1,
    fun _ hs => osc_at_order hc h₀ h U hd ht hs⟩

end KS.Microscopic.Path
