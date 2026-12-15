import KSRefinement.ExtractedJets

/-!
# Color invariance of the calculated one-step interaction

The finite cutoffs commute with conjugation. Local invariance of the
background on each ray therefore suffices for invariance of the full
density, via the absolutely convergent tail estimate.
-/
noncomputable section
namespace KS.Axial
open Cover Rooted Cube Wilson Tile.Box Real Filter Topology
open scoped Classical

theorem cut_gauge (R : ℝ) (z : Site) (a : SU2) (U : Links) :
    cutField R z (gauge (fun _ => a) U) = spinField a (cutField R z U) := by
  have he : treeInput R z (gauge (fun _ => a) U) =
      fun e => transport a (treeInput R z U e) := by
    funext e
    unfold treeInput
    split
    · rw [loop_gauge,transport_angle]
    exact (map_zero (transportL a)).symm
  apply lp.ext
  funext e
  exact congrFun (congrFun he e.1) e.2

theorem near_tendsto {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (v : Coeff Component n)
    (z : Site) (U : Links) :
    Tendsto (fun R : ℝ => near μ R v z U) atTop (𝓝 (density μ v z U)) := by
  have ht : Tendsto (fun R : ℝ => ‖v‖ * (exp (-μ*R) * amplitude^n)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using ((tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))).mul_const (amplitude^n)).const_mul ‖v‖
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_) ht
  rw [norm_sub_rev,Real.norm_eq_abs]
  exact restore hμ R v z U

end KS.Axial

namespace KS.Tile.ShellChart
open Axial Cover Trial Block Rooted Iteration Envelope Decay Smooth Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ} {s μ : ℝ}
  {Q : ShellChart A k} {Y : Q.Assignment} {a : KernelCost} {u : ℕ → ℝ} {v : Jets}

open Wilson

theorem CoverControl.taylor_color (H : CoverControl Y)
    (hc : ColorInvariant S.μ (A.atRatio m)) (d : Degree 5)
    (hd : ContDiffAt ℝ d.k (Y.backgroundRoot m d.ell) 0)
    (b : SU2) (x : LogField) :
    Y.taylorForm m d (fun _ => spinField b x) = Y.taylorForm m d (fun _ => x) := by
  let L (y : LogField) := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  let f := Y.backgroundRoot m d.ell
  have he : (f ∘ L (spinField b x)) =ᶠ[𝓝 (0:ℝ)] (f ∘ L x) := by
    have h₀ : ∀ᶠ t : ℝ in 𝓝 0, ‖t • x‖ ≤ H.radius/12 :=
      (continuousAt_id.smul continuousAt_const).norm.eventually
        (ge_mem_nhds (by simpa using div_pos H.small (by norm_num : (0:ℝ) < 12)))
    filter_upwards [h₀] with t ht
    change Y.coverRoot m d.ell (angles (t • spinField b x)) = _
    rw [spinField_smul]
    exact H.color hc b (angles_small ht) _
  have hr (y : LogField) : iteratedFDeriv ℝ d.k (f ∘ L y) 0 (fun _ => 1) =
      iteratedFDeriv ℝ d.k f 0 (fun _ => y) := by
    rw [iterated_linear_at _ (by rw [map_zero]; exact hd),map_zero]
    simp [L]
  unfold Assignment.taylorForm
  simp only [ContinuousMultilinearMap.smul_apply]
  rw [← hr (spinField b x),← hr x,iterated_eq he]

theorem CoverControl.represents_color (H : CoverControl Y)
    (hs : 0 < s) (hu : Subexponential u) (hb : PeriodicBounds Y 14 s u)
    (hc : ColorInvariant S.μ (A.atRatio m)) {hμ : 0 < μ} (hv : Y.Represents hμ m v) :
    ColorInvariant μ v := by
  obtain ⟨_,hr,_,hb'⟩ := H.convergence (n := 13) hs hu hb
  intro d z b U
  have := d.budget
  have := d.minDeg
  have hd := ((hb' m d.ell (mem_range.mpr (by omega)) 0 (by simpa using hr.le)).1.lower
    (show d.k ≤ 13 by omega)).smooth
  refine tendsto_nhds_unique (near_tendsto hμ (v d) z (Axial.gauge (fun _ => b) U))
    ((near_tendsto hμ (v d) z U).congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [near_form hμ hR,near_form hμ hR,← hv d _ (cut_local _ _ _),← hv d _ (cut_local _ _ _),
    cut_gauge,H.taylor_color hc d hd]

theorem stationary_output (Q : ShellChart A k) (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ c : KernelCost, ∀ μ : ℝ, ∀ hμ : 0 < μ, μ < c.rate →
      ∃ w : ℕ → Jets, (∀ m d, Axial.Canonical (w m d)) ∧
      (∀ m d, ‖w m d‖ ≤ tupleCost c μ d.k) ∧
      (∀ m, Q.stationaryAssignment.Represents hμ m (w m)) ∧
      (∀ m, ColorInvariant S.μ (A.atRatio m) → ColorInvariant μ (w m)) ∧
      ∀ m (d : Degree 5) (x : LogField), LocalField x →
        Tendsto (fun i => (d.k.factorial:ℝ)⁻¹ *
          iteratedFDeriv ℝ d.k (Q.stationaryAssignment.approximant m d.ell i) 0 (fun _ => x))
          atTop (𝓝 (form hμ 0 Cover.radius d.k (w m d) (fun _ => x))) := by
  obtain ⟨H⟩ := Q.stationary_control hA ha
  obtain ⟨_,hs,_,hu,h⟩ := Q.periodic_derivatives hA 14
  obtain ⟨c,hc⟩ := H.taylor_decay hs hu h
  refine ⟨c,fun μ hμ hm => ⟨hc.extract hm,hc.canonical hm,hc.norm_le hm,hc.represents hm hμ,
    fun m hi => H.represents_color hs hu h hi (hc.represents hm hμ m),?_⟩⟩
  exact fun m d _ hx => H.periodic_test hs hu h (hc.represents hm hμ m) d hx

end KS.Tile.ShellChart
