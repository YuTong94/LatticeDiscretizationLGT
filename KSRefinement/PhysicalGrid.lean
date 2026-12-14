import KSRefinement.ConditionalGrid
import KSRefinement.Cutoffs

/-!
# The conditional and unrestricted comparisons for the physical grid

The only weight tests are on single grids. No conditional laws, joint
couplings, or tail estimates are part of the hypotheses.
-/

noncomputable section
namespace KS.Model
open Tile Real MeasureTheory ProbabilityTheory Block Filter

variable {N T n i i₀ : ℕ} [NeZero N] [NeZero T] {M : Model N}
    {ρ c b A : ℝ} {S : Schedule} {F : Block.System S}

def blocked (M : Model N) (T n i : ℕ) [NeZero T] :=
  ((M.lattice T).laws n).μ.map (Binary.endpoint N T n i)

def conditioned (M : Model N) (T : ℕ) [NeZero T] {k : ℕ} (hi : i ≤ n)
    (hi' : 5 ≤ i) (hk : 0 < k) (c b : ℝ) :=
  (cond ((M.lattice T).laws n).μ (kept N T hi hi' hk c b)).map (Binary.endpoint N T n i)

theorem grid_tv_regular {I : Interaction S} (hi : I.Regular) (h : Rules M T S.k i₀ S.μ ρ I.atRatio c b A)
    (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b) (ha : 0 ≤ A) :
    ∃ C q y : ℝ, 0 < C ∧ 0 < q ∧ ∀ i (hi' : 5 ≤ i), i₀ ≤ i → y ≤ level N i →
      ∀ n m (hn : Grouped S.k n i) (hm : n ≤ m),
      Comparison.tv (M.conditioned T hn.le hi' S.steps c b)
        (M.conditioned T (hn.le.trans hm) hi' S.steps c b) ≤
          4 * logCost (1+A) C (level N n) (level N i) ∧
      Comparison.tv (M.blocked T n i) (M.blocked T m i) ≤
        lawCost (1+A) C q (level N n) (level N i) := by
  obtain ⟨C,hC,hU⟩ := Trial.uniform_regular I hi N T hr
  obtain ⟨q,y,hq,hf⟩ := h.failure hi S.steps hr hc hb ha
  refine ⟨C,q,y,hC,hq,fun i hi' h₀ hy n m hn hm => ?_⟩
  letI := ((M.lattice T).laws n).prob
  letI := ((M.lattice T).laws m).prob
  have hl := hf i n hn.le hi' h₀ hy
  have hr' := hf i m (hn.le.trans hm) hi' h₀ hy
  have he : 0 ≤ Tile.residual N i A + C * exp (Trial.exponent N n i) + Tile.residual N i A := by
    unfold Tile.residual
    positivity
  have hp := h.endpoint ha S.positive hn.le hi' S.steps h₀
  have hq' := h.endpoint ha S.positive (hn.le.trans hm) hi' S.steps h₀
  have ht := Transport.Endpoint.comparison hp hq' (Trial.weight_ratio _ (hU n m i hm hn))
    he (Binary.measurable_endpoint _ _ _ _) (Binary.measurable_endpoint _ _ _ _)
    (kept_measurable _ _ _ _ _ _ _) (kept_measurable _ _ _ _ _ _ _)
    (mass_of_rare hq (kept_measurable _ _ _ _ _ _ _) hl)
    (mass_of_rare hq (kept_measurable _ _ _ _ _ _ _) hr')
  have hcost : 4 * (Tile.residual N i A + C * exp (Trial.exponent N n i) + Tile.residual N i A) ≤
      4 * logCost (1+A) C (level N n) (level N i) := by
    unfold logCost Tile.residual
    have hh := mul_nonneg ha (mul_nonneg hC.le (exp_pos (Trial.exponent N n i)).le)
    unfold Trial.exponent at *
    linarith only [hh,exp_pos (-2*level N i)]
  refine ⟨ht.1.trans hcost,ht.2.trans ?_⟩
  rw [lawCost]
  linarith only [hcost,hl,hr']

theorem grid_tv (h : Rules M T S.k i₀ S.μ ρ F.interaction.atRatio c b A)
    (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b) (ha : 0 ≤ A) :
    ∃ C q y : ℝ, 0 < C ∧ 0 < q ∧ ∀ i (hi' : 5 ≤ i), i₀ ≤ i → y ≤ level N i →
      ∀ n m (hn : Grouped S.k n i) (hm : n ≤ m),
      Comparison.tv (M.conditioned T hn.le hi' S.steps c b)
        (M.conditioned T (hn.le.trans hm) hi' S.steps c b) ≤
          4 * logCost (1+A) C (level N n) (level N i) ∧
      Comparison.tv (M.blocked T n i) (M.blocked T m i) ≤
        lawCost (1+A) C q (level N n) (level N i) :=
  grid_tv_regular F.regular h hr hc hb ha

theorem grid_power (h : Rules M T S.k i₀ S.μ ρ F.interaction.atRatio c b A)
    (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b) (ha : 0 ≤ A)
    (K D : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ i j, Grouped S.k n i ∧ Grouped S.k i j ∧
      Scales (level N n) (level N i) (level N j) K D ∧
      ∀ m ≥ n, Comparison.tv (M.blocked T n i) (M.blocked T m i) ≤ B * exp (-level N n / 32) := by
  obtain ⟨C,q,y,hC,hq,ht⟩ := grid_tv h hr hc hb ha
  let D₀ := max D (max y (level N (max 5 i₀)))
  refine ⟨4*(1+A)*(1+C)+2,by positivity,?_⟩
  filter_upwards [choose_scales_rounded N S.k S.steps K D₀ hK,
    (level_top N).eventually (law_polynomial (K := K) (T := D)
      (le_add_of_nonneg_right ha) hC hq)] with n hn hp
  obtain ⟨i,j,hi,hj,hs,_⟩ := hn
  have hh := (le_max_right D _).trans (hs.large.trans hs.order)
  have hlev : level N (max 5 i₀) ≤ level N i := (le_max_right _ _).trans hh
  have hei : max 5 i₀ ≤ i := by
    unfold level at hlev
    exact_mod_cast (le_of_mul_le_mul_right (le_of_add_le_add_left hlev)
      (log_pos (by norm_num : (1:ℝ) < 2)))
  have hs' : Scales (level N n) (level N i) (level N j) K D :=
    {hs with large := (le_max_left _ _).trans hs.large}
  refine ⟨i,j,hi,hj,hs',fun m hm => ?_⟩
  exact (ht i (le_trans (le_max_left _ _) hei) (le_trans (le_max_right _ _) hei)
    ((le_max_left _ _).trans hh) n m hi hm).2.trans (hp _ _ hs')

end KS.Model
