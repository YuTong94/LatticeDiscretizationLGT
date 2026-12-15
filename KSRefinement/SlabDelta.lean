import KSRefinement.SlabConcentration

/-!
# The initial point mass for an exponential-coordinate parametrix

After extracting the free normal density, continuity of the remaining
factor at time zero suffices. Bounds on this factor may depend on the
lattice here.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}


variable {U : Config N} {F : ℝ → CF N}

theorem starts_of_normal (hg : 0 < G) (h : LinkBox d)
    (A : ℝ → Angular N → ℝ) (hc : Continuous (uncurry A)) (h₀ : A 0 0 = 1)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), (∀ V ∉ domain U d, (F s V).re = 0) ∧
      (∀ x, ‖x‖ < d → arrayJac d x * (F s (terminal U x)).re =
        Shell.density (variance G s) x * A s x)) :
    StartsAt F U := by
  intro g u hu
  let f (s : ℝ) (x : Angular N) := A s x * (g s (terminal U x)).re
  have hm (s : ℝ) : Measurable (f s) := ((hc.comp (continuous_const.prodMk continuous_id)).mul
    (Complex.continuous_re.comp ((g s).continuous.comp (terminal_cont U)))).measurable
  have hl (x : ℝ → Angular N) (hx : Tendsto x (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun s => f s (x s)) (𝓝[>] 0) (𝓝 (u U).re) := by
    have h₁ := (hc.tendsto (0,0)).comp
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds hx)
    have h₂ := ((terminal_cont U).tendsto 0).comp hx
    rw [terminal_zero] at h₂
    simpa only [f,uncurry,comp_def,id_eq,h₀,one_mul] using
      h₁.mul (Complex.continuous_re.continuousAt.tendsto.comp (hu.eval h₂))
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : Angular N) d)).exists_bound_of_continuousOn hc.continuousOn
  have hb : ∃ B, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, ‖x‖ < d → |f s x| ≤ B := by
    refine ⟨M*(‖u‖+1),?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      hu.norm.eventually (ge_mem_nhds (lt_add_one ‖u‖))] with s hs hs'
    intro x hx
    have ha : |A s x| ≤ M := (Real.norm_eq_abs _).symm.trans_le
      (hM (s,x) ⟨⟨hs.1.le,hs.2.le⟩,mem_closedBall_zero_iff.mpr hx.le⟩)
    unfold f
    rw [abs_mul]
    exact mul_le_mul ha (((Complex.abs_re_le_norm _).trans
      ((g s).norm_coe_le_norm _)).trans hs') (abs_nonneg _) ((abs_nonneg _).trans ha)
  apply (concentrate hg h.pos (Eventually.of_forall hm) hb hl).congr'
  filter_upwards [he] with s hs
  have hcont (v : CF N) : Continuous (fun W => (v W).re) := Complex.continuous_re.comp v.continuous
  rw [terminal_integral h U ((hcont (g s)).mul (hcont (F s)))
    (fun V hv => by rw [hs.1 V hv,mul_zero])]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  unfold f
  rw [← mul_assoc,← hs.2 _ (mem_ball_zero_iff.mp hx)]
  ring

theorem starts_of_chart (hg : 0 < G) (h : LinkBox d)
    (A : ℝ → Angular N → ℝ) (hc : Continuous (uncurry A))
    (h₀ : A 0 0 = (linkScale d ^ Fintype.card (Link N))⁻¹)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), (∀ V ∉ domain U d, (F s V).re = 0) ∧
      (∀ x, ‖x‖ < d → (F s (terminal U x)).re =
        Shell.density (variance G s) x * A s x)) :
    StartsAt F U := by
  refine starts_of_normal hg h (fun s x => arrayJac d x * A s x)
    (((arrayJac_smooth d 0).continuous.comp continuous_snd).mul hc) ?_ ?_
  · dsimp only
    rw [arrayJac_zero,h₀,mul_inv_cancel₀ (pow_ne_zero _ h.scale_pos.ne')]
  filter_upwards [he] with s hs
  exact ⟨hs.1,fun x hx => by rw [hs.2 x hx,mul_left_comm]⟩

end KS.Microscopic
