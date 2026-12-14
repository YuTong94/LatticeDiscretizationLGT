import KSRefinement.HeatProduct

/-!
# Uniform convergence on bounded continuous row tests

The norm bound on test rows is independent of the subdivision index.
The rows themselves may vary with the approximation and with either
endpoint of the time slab.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real Set Topology Filter MeasureTheory Function

variable {N : ℕ} [NeZero N] {G a t ε : ℝ} {hG : 0 < G}
  (B : Family N hG a) (P : Family N hG 0)

def stepTime (t : ℝ) (j : ℕ) := t/((j+1:ℕ):ℝ)

theorem stepTime_pos (ht : 0 < t) (j : ℕ) : 0 < stepTime t j := by
  unfold stepTime
  positivity

theorem stepTime_mul (t : ℝ) (j : ℕ) : ((j+1:ℕ):ℝ)*stepTime t j = t := by
  rw [stepTime,mul_div_cancel₀ _ (by positivity)]

theorem stepTime_small (t : ℝ) : Tendsto (stepTime t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

def approx (a t : ℝ) (j : ℕ) : SlabKernel N := P.product a (stepTime t j) (j+1)

theorem approx_continuous (a t : ℝ) (j : ℕ) : Continuous (uncurry (P.approx a t j)) :=
  P.product_continuous a _ _

theorem approx_le (a : ℝ) (ht : 0 < t) (j : ℕ) (U V : Config N) :
    0 ≤ P.approx a t j U V ∧ P.approx a t j U V ≤ P.k t U V := by
  have h := P.product_le a (stepTime_pos ht j) (Nat.succ_pos j) U V
  rw [stepTime_mul] at h
  exact h

theorem global_error (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ f : CF N,
      ‖B.S t f - (P.alternate a (stepTime t j))^[j+1] f‖ ≤ ε * ‖f‖ := by
  obtain ⟨δ,hδ,h⟩ := B.local_error P (div_pos hε ht)
  filter_upwards [(stepTime_small t).eventually (ge_mem_nhds hδ)] with j hj
  intro f
  have hp := stepTime_pos ht j
  simpa only [stepTime_mul,div_mul_cancel₀ _ ht.ne'] using
    B.telescope P hp.le (div_pos hε ht).le (h _ ⟨hp.le,hj⟩) (j+1) f

theorem row_estimate (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ U : Config N, ∀ f : Config N → ℝ, Continuous f →
      ∀ C : ℝ, 0 ≤ C → (∀ V, |f V| ≤ C) →
      |(∫ V, B.k t U V * f V ∂spatialHaar N) -
        ∫ V, P.approx a t j U V * f V ∂spatialHaar N| ≤ ε * C := by
  filter_upwards [B.global_error P ht hε] with j hj
  intro U f hf C hc hb
  let g : CF N := ⟨fun V => (f V:ℂ),Complex.continuous_ofReal.comp hf⟩
  have hg : ‖g‖ ≤ C := by
    apply (ContinuousMap.norm_le _ hc).mpr
    intro V
    change ‖(f V:ℂ)‖ ≤ C
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hb V
  have hh := ((B.S t g - (P.alternate a (stepTime t j))^[j+1] g).norm_coe_le_norm U).trans
    ((hj g).trans (mul_le_mul_of_nonneg_left hg hε.le))
  rw [ContinuousMap.sub_apply,B.action ht,
    P.product_apply a (stepTime_pos ht j) (Nat.succ_pos j)] at hh
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← integral_complex_ofReal,
    ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,B.real_k ht]
  exact hh

theorem k_bound (t : ℝ) (U V : Config N) : |B.k t U V| ≤ ‖B.K t‖ :=
  (Complex.abs_re_le_norm _).trans ((B.K t).norm_coe_le_norm _)

theorem approx_bound (a : ℝ) (ht : 0 < t) (j : ℕ) (U V : Config N) :
    |P.approx a t j U V| ≤ ‖P.K t‖ := by
  obtain ⟨hn,h⟩ := P.approx_le a ht j U V
  rw [abs_of_nonneg hn]
  exact h.trans ((le_abs_self _).trans (P.k_bound t U V))

end KS.Hamiltonian.Poly.Family
