import KSRefinement.HeatVariation

/-!
# Relative errors for an approximate solution of the heat equation
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}
namespace Family
variable (B : Family N hG a) (P : Family N hG 0)

open Set

/-- This argument does not divide by the evolving function. Positivity
of the true kernel then forces positivity at the other endpoint. -/
theorem sandwich {K D : ℝ} {F : ℝ → ℝ} (ht : 0 < t)
    (hf : ContinuousOn F (Ioc 0 t)) (h₀ : Tendsto F (𝓝[>] 0) (𝓝 K))
    (hd : ∀ s ∈ Ioo 0 t, ∃ y, HasDerivAt F y s ∧ |y| ≤ D * F s) :
    exp (-(t*D)) * F t ≤ K ∧ K ≤ exp (t*D) * F t := by
  choose! g hg h using hd
  have hder (d s : ℝ) (hs : s ∈ interior (Ioc 0 t)) :
      HasDerivAt (fun r => exp (r*d) * F r) (exp (s*d) * (d * F s + g s)) s := by
    rw [interior_Ioc] at hs
    apply ((((hasDerivAt_id' s).mul_const d).exp).mul (hg s hs)).congr_deriv
    ring
  have hm (d : ℝ) : ContinuousOn (fun r => exp (r*d) * F r) (Ioc 0 t) :=
    (continuous_id.mul continuous_const).rexp.continuousOn.mul hf
  have hn : MonotoneOn (fun r => exp (r*D)*F r) (Ioc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc ..) (hm _) (f' := fun s =>
      exp (s*D) * (D*F s + g s)) (fun s hs => (hder _ s hs).hasDerivWithinAt) ?_
    rw [interior_Ioc]
    intro s hs
    exact mul_nonneg (exp_pos _).le (by linarith only [(abs_le.mp (h s hs)).1])
  have hl : AntitoneOn (fun r => exp (r*(-D))*F r) (Ioc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc ..) (hm _) (f' := fun s =>
      exp (s*(-D)) * (-D*F s + g s)) (fun s hs => (hder _ s hs).hasDerivWithinAt) ?_
    rw [interior_Ioc]
    intro s hs
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (by linarith only [(abs_le.mp (h s hs)).2])
  have lim (d : ℝ) : Tendsto (fun r => exp (r*d)*F r) (𝓝[>] 0) (𝓝 K) := by
    have h' : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,exp_zero,one_mul] using ((h'.mul_const d).rexp.mul h₀)
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc 0 t :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds ht)
  rw [← mul_neg]
  exact ⟨ge_of_tendsto (lim (-D)) (he.mono fun s hs => hl hs ⟨ht,le_rfl⟩ hs.2),
    le_of_tendsto (lim D) (he.mono fun s hs => hn hs ⟨ht,le_rfl⟩ hs.2)⟩

def convolve (F : ℝ → CF N) (t : ℝ) (U : Config N) (s : ℝ) :=
  (B.S (t-s) (F s) U).re

theorem continuous_convolve {F : ℝ → CF N} (hc : ContinuousOn F (Ioc 0 t)) (U : Config N) :
    ContinuousOn (B.convolve F t U) (Ioc 0 t) := by
  intro s hs
  have hl : Tendsto (fun r => t-r) (𝓝[Ioc 0 t] s) (𝓝[Ici 0] (t-s)) :=
    tendsto_inf.mpr ⟨(continuous_const.sub continuous_id).continuousAt.continuousWithinAt,
      tendsto_principal.mpr (mem_of_superset self_mem_nhdsWithin fun _ h => sub_nonneg.mpr h.2)⟩
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (B.joint_limit hl (sub_nonneg.mpr hs.2) (hc s hs) U)

theorem kernel_sandwich {F : ℝ → CF N} {U V : Config N} {D : ℝ} (ht : 0 < t)
    (hc : ContinuousOn F (Ioc 0 t))
    (h₀ : Tendsto (B.convolve F t U) (𝓝[>] 0) (𝓝 (B.k t U V)))
    (hd : ∀ s ∈ Ioo 0 t, ∃ d v : CF N, HasDerivAt F d s ∧ Graph G a (F s) v ∧
      |∫ W, B.k (t-s) U W * ((d W).re + (v W).re) ∂spatialHaar N| ≤
        D * ∫ W, B.k (t-s) U W * (F s W).re ∂spatialHaar N) :
    exp (-(t*D)) * (F t U).re ≤ B.k t U V ∧
      B.k t U V ≤ exp (t*D) * (F t U).re := by
  have h (s) (hs : s ∈ Ioo 0 t) : ∃ y, HasDerivAt (B.convolve F t U) y s ∧
      |y| ≤ D * B.convolve F t U s := by
    obtain ⟨d,v,hf,hv,he⟩ := hd s hs
    exact ⟨_,B.moving_real hs.2 hf hv U,by rw [convolve,B.action_real (sub_pos.mpr hs.2)]; exact he⟩
  simpa only [convolve,sub_self,initial] using sandwich ht (B.continuous_convolve hc U) h₀ h

end Family
end KS.Hamiltonian.Poly
