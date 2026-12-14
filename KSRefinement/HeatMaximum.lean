import KSRefinement.LinkMaximum

/-!
# The parabolic minimum principle

On the compact cylinder up to time T consider exp(−t)(Re u + M).
A negative minimum at positive time would have a positive time derivative,
contradicting the sign of the left derivative there. This also works when
the minimum is attained at the terminal time.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Topology Set Filter Real

private theorem left_slope {f : ℝ → ℝ} {t v : ℝ} (ht : 0 < t) (hd : HasDerivAt f v t)
    (h : ∀ s ∈ Icc 0 t, f t ≤ f s) : v ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht)] with x hx
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hx.2.le) (sub_nonneg.mpr
    (h _ ⟨by linarith [hx.1], by linarith [hx.2]⟩))

variable {N : ℕ} [NeZero N] {G a M T : ℝ}

structure Solution (G a : ℝ) (u v : ℝ → CF N) : Prop where
  continuous : ContinuousOn u (Ici 0)
  spatial : ∀ t, 0 < t → Graph G a (u t) (v t)
  time : ∀ t, 0 < t → ∀ U, HasDerivAt (fun s => u s U) (-v t U) t

namespace Solution
variable {u v w z : ℝ → CF N}

theorem add (hu : Solution G a u v) (hw : Solution G a w z) :
    Solution G a (u+w) (v+z) := by
  refine ⟨hu.continuous.add hw.continuous,fun t ht => (hu.spatial t ht).add
    (hw.spatial t ht),fun t ht U => ?_⟩
  exact ((hu.time t ht U).add (hw.time t ht U)).congr_deriv (by
    rw [Pi.add_apply,ContinuousMap.add_apply,neg_add])

theorem smul (hu : Solution G a u v) (c : ℂ) : Solution G a (c • u) (c • v) := by
  have hc : ContinuousOn (fun t => c • u t) (Ici 0) := continuousOn_const.smul hu.continuous
  refine ⟨hc,fun t ht =>
    (hu.spatial t ht).smul c,fun t ht U => ?_⟩
  exact ((hu.time t ht U).const_mul c).congr_deriv (by
    rw [Pi.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_neg])

private theorem contradiction_at_min {w : ℝ → ℝ} (hw : ∀ r, 0 < w r)
    (dw : ∀ r, HasDerivAt w (-w r) r) {t : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hn : f t + M < 0)
    (hm : ∀ r ∈ Icc 0 t, w t * (f t + M) ≤ w r * (f r + M))
    {d : ℝ} (hd : 0 ≤ d) (hf : HasDerivAt f d t) : False := by
  have h := (dw t).mul (hf.add_const M)
  have hl := left_slope ht h hm
  have hp : 0 < w t * (d - (f t + M)) :=
    mul_pos (hw _) (by linarith only [hd,hn])
  linarith only [hp,hl]

private theorem scalar {X : Type} [TopologicalSpace X] [CompactSpace X]
    (w : ℝ → ℝ) (hw : ∀ r, 0 < w r) (dw : ∀ r, HasDerivAt w (-w r) r)
    (u : ℝ → X → ℝ) (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hs : ∀ t, 0 < t → ∀ V, (∀ W, u t V ≤ u t W) → u t V ≤ 0 →
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun r => u r V) d t)
    (hM : 0 ≤ M) (h₀ : ∀ U, -M ≤ u 0 U) (hT : 0 ≤ T) (U : X) : -M ≤ u T U := by
  let q := fun p : ℝ × X => w p.1 * (u p.1 p.2 + M)
  let s := Icc 0 T ×ˢ (univ : Set X)
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun r => (dw r).continuousAt
  have hq : ContinuousOn q s :=
    (hwc.comp continuous_fst).continuousOn.mul (hc.add continuousOn_const)
  obtain ⟨⟨t,V⟩,⟨⟨ht,ht'⟩,_⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_univ).exists_isMinOn
      ⟨(T,U),⟨hT,le_rfl⟩,mem_univ _⟩ hq
  by_contra! h
  have hn : q (t,V) < 0 := (hm (show (T,U) ∈ s from ⟨⟨hT,le_rfl⟩,mem_univ _⟩)).trans_lt
    (mul_neg_of_pos_of_neg (hw _) (show u T U + M < 0 by linarith only [h]))
  have hf : u t V + M < 0 := neg_of_mul_neg_right hn (hw _).le
  have ht₀ : 0 < t := by
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl|h'
    · linarith only [hf,h₀ V]
    exact h'
  have hmin : ∀ W, u t V ≤ u t W := by
    intro W
    have he : q (t,V) ≤ q (t,W) := hm (show (t,W) ∈ s from ⟨⟨ht,ht'⟩,mem_univ _⟩)
    exact le_of_add_le_add_right (le_of_mul_le_mul_left he (hw _))
  obtain ⟨d,hd,hder⟩ := hs t ht₀ V hmin (by linarith only [hf,hM])
  exact contradiction_at_min hw dw (f := fun r => u r V) ht₀ hf (fun r hr =>
    hm (show (r,V) ∈ s from ⟨⟨hr.1,hr.2.trans ht'⟩,mem_univ _⟩)) hd hder

theorem lower (hu : Solution G a u v) (hG : 0 < G) (hM : 0 ≤ M)
    (h₀ : ∀ U, -M ≤ (u 0 U).re) (hT : 0 ≤ T) (U : Config N) : -M ≤ (u T U).re := by
  refine scalar (fun r => exp (-r)) (fun _ => exp_pos _) ?_ (fun t V => (u t V).re) ?_ ?_ hM h₀ hT U
  · intro r
    simpa using (hasDerivAt_id' r).neg.exp
  · have h : ContinuousOn (u ∘ Prod.fst) (Icc 0 T ×ˢ (univ : Set (Config N))) :=
      hu.continuous.comp continuous_fst.continuousOn fun _ h => h.1.1
    exact Complex.continuous_re.comp_continuousOn (h.eval continuous_snd.continuousOn)
  intro t ht V hm hn
  refine ⟨_,?_,real_deriv (hu.time t ht V)⟩
  rw [Complex.neg_re,neg_nonneg]
  exact (hu.spatial t ht).minimum hG hm hn

theorem contraction (hu : Solution G a u v) (hG : 0 < G) (hT : 0 ≤ T) : ‖u T‖ ≤ ‖u 0‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro U
  apply by_phase (norm_nonneg _)
  intro c
  exact (hu.smul c).lower hG (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun W => phase_bound c _ ((u 0).norm_coe_le_norm W)) hT U

end Solution
end KS.Hamiltonian.Poly
