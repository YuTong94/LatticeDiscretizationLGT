import KSRefinement.HeatRows

/-!
# Uniform kernel convergence of the symmetric splitting

Join a subdivided half-slab to its transpose. Each integral error can
then be estimated on bounded rows, including rows of the approximants.
The constants in this convergence statement may depend on the lattice.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real Set Topology Filter MeasureTheory Function

variable {N : ℕ} [NeZero N] {G a t : ℝ} {hG : 0 < G}
  (B : Family N hG a) (P : Family N hG 0)

def trotter (a t : ℝ) (j : ℕ) :=
  KS.Kernel.comp (spatialHaar N) (P.approx a (t/2) j) (flip (P.approx a (t/2) j))

theorem trotter_continuous (a t : ℝ) (j : ℕ) : Continuous (uncurry (P.trotter a t j)) := by
  letI := Projection.config_probability N
  have h := P.approx_continuous a (t/2) j
  exact KS.Kernel.continuous_comp h (h.comp continuous_swap)

theorem trotter_symm (a t : ℝ) (j : ℕ) (U V : Config N) :
    P.trotter a t j U V = P.trotter a t j V U := by
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => mul_comm _ _)

theorem half_kernel (ht : 0 < t) (U V : Config N) :
    B.k t U V = ∫ W, B.k (t/2) U W * B.k (t/2) V W ∂spatialHaar N := by
  have h := B.compose (half_pos ht) (half_pos ht) U V
  rw [add_halves] at h
  rw [h]
  exact integral_congr_ae (Eventually.of_forall (fun W => by dsimp only; rw [B.symmetric (half_pos ht) W V]))

theorem trotter_le (a : ℝ) (ht : 0 < t) (j : ℕ) (U V : Config N) :
    0 ≤ P.trotter a t j U V ∧ P.trotter a t j U V ≤ P.k t U V := by
  have hp := half_pos ht
  have h := P.approx_le a hp j
  have hi (K : SlabKernel N) (hK : Continuous (uncurry K)) :
      Integrable (fun W => K U W * K V W) (spatialHaar N) :=
    ((hK.comp (continuous_const.prodMk continuous_id)).mul
      (hK.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [P.half_kernel ht]
  exact ⟨integral_nonneg (fun W => mul_nonneg (h U W).1 (h V W).1),
    integral_mono (hi _ (P.approx_continuous a _ j)) (hi _ (P.continuous_k _))
      (fun W => mul_le_mul (h U W).2 (h V W).2 (h V W).1 (P.nonnegative hp _ _))⟩

theorem uniform_kernel (ht : 0 < t) :
    TendstoUniformly (fun j => uncurry (P.trotter a t j)) (uncurry (B.k t)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hp := half_pos ht
  let c := ‖B.K (t/2)‖ + ‖P.K (t/2)‖
  have hc : 0 < c + 1 := by unfold c; positivity
  let δ := ε / (c+1)
  have hd : 0 < δ := div_pos hε hc
  filter_upwards [B.row_estimate P hp hd] with j hj
  rintro ⟨U,V⟩
  have h₁ := hj U (B.k (t/2) V) ((B.continuous_k _).comp
    (continuous_const.prodMk continuous_id)) _ (norm_nonneg _) (B.k_bound _ V)
  have h₂ := hj V (P.approx a (t/2) j U) ((P.approx_continuous _ _ _).comp
    (continuous_const.prodMk continuous_id)) _ (norm_nonneg _) (P.approx_bound a hp j U)
  simp_rw [mul_comm _ (P.approx a (t/2) j U _)] at h₂
  change dist (B.k t U V) (P.trotter a t j U V) < ε
  rw [B.half_kernel ht,Real.dist_eq,trotter,KS.Kernel.comp]
  apply lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂))
  rw [← mul_add]
  change δ * c < ε
  calc
    _ < δ * (c + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hd
    _ = ε := div_mul_cancel₀ _ hc.ne'

end KS.Hamiltonian.Poly.Family
