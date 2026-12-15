import KSRefinement.CoordinateCut

/-!
# Simultaneous margins for the sharp region and the smooth cutoff

Choose the cutoff radius before reducing the normal window. This ensures
that the cutoff is inactive everywhere in the retained part of the fiber.
-/
noncomputable section
namespace KS.Flat

variable {k : ℕ}

structure TrimBounds (R : Radii k) (d : MorseParameters) (δ ε ω ℓ u : ℝ) : Prop
    extends SliceBounds R d δ ε ω ℓ where
  positive : 0 < u
  room : u < d.image
  inactive : d.root * (R.C*(sharpCost k*ε) + ω + d.L*δ) ≤ u/2
  inner_range : 2*d.inverse*u ≤ d.a
  chart : 2*d.C*(2*d.inverse*u + (d.L + originCost k)*δ) < min R.d (1/3)

theorem trim_bounds (R : Radii k) (d : MorseParameters) :
    ∃ σ ω κ u : ℝ, 0 < σ ∧ 0 < ω ∧ 0 < κ ∧ 0 < u ∧
      ∀ {δ ε ℓ : ℝ}, 0 ≤ δ → δ ≤ σ → 0 < ε → ε ≤ σ → 0 < ℓ → ℓ ≤ κ*ε →
        TrimBounds R d δ ε ω ℓ u := by
  obtain ⟨s,w,κ,hs,hw,hκ,hh⟩ := slice_bounds R d
  have hi := d.inverse_pos
  have hr := d.root_pos
  have ht := d.image_pos
  let u := min (d.image/2) (κ*s/(2*d.inverse))
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have hu' : u < d.image := (min_le_left ..).trans_lt (half_lt_self ht)
  have ha : 2*d.inverse*u ≤ κ*s := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let q := u/2/d.root
  have hq : 0 < q := by unfold q; positivity
  let ω := min w (q/4)
  have hω : 0 < ω := lt_min hw (by positivity)
  obtain ⟨p,hp,hf⟩ := small_multiple (|R.C| *sharpCost k) hω
  obtain ⟨a,hb,hg⟩ := small_multiple d.L hω
  obtain ⟨b,hc,hj⟩ := small_multiple (|R.C| *κ) hω
  let σ := min (min s p) (min a b)
  have hσ : 0 < σ := lt_min (lt_min hs hp) (lt_min hb hc)
  refine ⟨σ,ω,κ,u,hσ,hω,hκ,hu,?_⟩
  intro δ ε ℓ hδ hsδ hε hsε hℓ hk
  have hs' : σ ≤ s := (min_le_left ..).trans (min_le_left ..)
  have h := hh hδ (hsδ.trans hs') hε (hsε.trans hs') hℓ hk
  have hl := hh hδ (hsδ.trans hs') hs le_rfl (by positivity : 0 < 2*d.inverse*u) ha
  have hw' : ω ≤ w := min_le_left ..
  have he : R.C*ℓ ≤ ω := calc
    _ ≤ |R.C| *(κ*ε) := mul_le_mul (le_abs_self _) hk hℓ.le (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (hj ε hε.le (hsε.trans ((min_le_right ..).trans (min_le_right ..)))).le
  have ho : R.C*(sharpCost k*ε) + ω + d.L*δ < d.domain := by linarith only [h.outer,hw']
  refine ⟨{ h with normal := hω, projection := he, outer := ho },hu,hu',?_,
    hl.range,hl.coordinate⟩
  have hm : R.C*(sharpCost k*ε) ≤ ω := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self R.C)
      (sharpCost_nonneg k)) hε.le).trans (hf ε hε.le
        (hsε.trans ((min_le_left ..).trans (min_le_right ..)))).le
  have hn := hg δ hδ (hsδ.trans ((min_le_right ..).trans (min_le_left ..)))
  rw [mul_comm]
  apply (le_div_iff₀ hr).mp
  change _ ≤ q
  have ho' : ω ≤ q/4 := min_le_right ..
  linarith only [hm,hn,ho',hq]

end KS.Flat
