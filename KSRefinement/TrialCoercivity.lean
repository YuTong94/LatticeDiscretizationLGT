import KSRefinement.TrialBounds

/-!
# Uniform coercivity of the full finite polynomial

The constants are common to all endpoint meshes and all dyadic
microscopic ratios. The quadratic part used in the estimate is the
one generated inside the interaction, independent of its seed.
-/

noncomputable section
namespace KS.Trial
open SlabTime Block

variable {c μ B t δ : ℝ} {S : Schedule} {N T : ℕ} [NeZero N] [NeZero T]

def radius (hc : Short c) (hm : 0 < μ) (B : ℝ) :=
  min (small hc) (coerciveRate c / (2*(1+totalPrice hm B)))

theorem radius_pos (hc : Short c) (hm : 0 < μ) (hb : 0 ≤ B) :
    0 < radius hc hm B :=
  lt_min (small_pos hc) (div_pos (coerciveRate_pos hc.1)
    (by have := totalPrice_nonneg hm hb; positivity))

theorem radius_le (hc : Short c) (hm : 0 < μ) (B : ℝ) : radius hc hm B ≤ 1 :=
  (min_le_left _ _).trans (small_le hc)

theorem absorb (hc : Short c) (hm : 0 < μ) (hb : 0 ≤ B) :
    totalPrice hm B * radius hc hm B ≤ coerciveRate c / 2 := by
  have hr := radius_pos hc hm hb
  have ht := totalPrice_nonneg hm hb
  have h := (le_div_iff₀ (by positivity : 0 < 2*(1+totalPrice hm B))).mp
    (show radius hc hm B ≤ _ from min_le_right _ _)
  linarith only [h,hr]

theorem principal_value (A : Interaction S) (r : ℕ) :
    A.atRatio r principal = coefficient S.short (by positivity : 0 < 2^r)
      S.positive S.G.decay := by
  have he : S.G.ratio (S.base r) (S.depth r) = 2^r := by
    rw [S.ratio]
    have h := S.stage_base r 0
    rw [Nat.add_zero,mul_zero,Nat.add_zero] at h
    rw [h]
  change A.first.x principal (S.base r) (S.depth r) = _
  rw [A.first.gaussian principal principal_gaussian]
  have hp : 0 < S.G.ratio (S.base r) (S.depth r) := he.symm ▸ by positivity
  change coefficient S.short hp S.positive S.G.decay = _
  exact (show ∀ (m : ℕ) (hm : 0 < m), m = 2^r →
    coefficient S.short hm S.positive S.G.decay =
    coefficient S.short (by positivity : 0 < 2^r) S.positive S.G.decay from
    fun m _ e => by subst m; rfl) _ hp he

theorem action_lower (A : Interaction S) (r : ℕ) (hb : 0 ≤ B)
    (hv : ∀ d, ‖A.atRatio r d‖ ≤ B)
    (ht : 0 < t) (hd : t ≤ radius S.short S.positive B)
    {U : SpaceTime N T} (h : Axial.Regular (radius S.short S.positive B) (Grid.lift U)) :
    coerciveRate S.c / 2 * Grid.W U ≤ t * action S.μ t U (A.atRatio r) := by
  have hr := (abs_le.mp (remainder_bound S.positive ht hd (radius_le _ _ _) h hv)).1
  rw [principal_value] at hr
  have hg := gaussian_coercivity S.short (by positivity : 0 < 2^r) S.positive S.G.decay
    (ht.le.trans hd) (min_le_left _ _) h
  have hs := mul_le_mul_of_nonneg_right (absorb S.short S.positive hb) (Grid.W_nonneg U)
  unfold sector at hr
  linarith! only [hr,hg,hs]

structure Control (μ : ℝ) (v : ℕ → Jets) where
  cutoff : ℝ
  rate : ℝ
  bound : ℝ
  positive : 0 < cutoff
  small : cutoff ≤ 1
  good : 0 < rate
  nonneg : 0 ≤ bound
  bounds : ∀ {n m : ℕ} [NeZero n] [NeZero m] (r : ℕ) {s : ℝ}, 0 < s → s ≤ cutoff →
    ∀ U : SpaceTime n m, Axial.Regular cutoff (Grid.lift U) →
    rate * Grid.W U ≤ s * action μ s U (v r) ∧ s * action μ s U (v r) ≤ bound * Grid.W U

def control (A : Interaction S) (hA : A.Regular) : Control S.μ A.atRatio := by
  let B := (A.initial hA).choose
  have hb : 0 ≤ B := (A.initial hA).choose_spec.1.le
  have hv := (A.initial hA).choose_spec.2
  refine ⟨radius S.short S.positive B,coerciveRate S.c / 2,totalPrice S.positive B,
    radius_pos _ _ hb,radius_le _ _ _,half_pos (coerciveRate_pos S.short.1),
    totalPrice_nonneg _ hb,?_⟩
  intro n m _ _ r s hs hd U h
  exact ⟨action_lower A r hb (hv r) hs hd h,(le_abs_self _).trans
    (action_upper S.positive hs (hd.trans (radius_le _ _ _)) (hs.le.trans hd)
      (radius_le _ _ _) h (hv r))⟩

end KS.Trial
