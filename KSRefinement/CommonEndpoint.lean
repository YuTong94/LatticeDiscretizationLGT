import KSRefinement.SingleStep

/-!
# A common open support and the terminal comparison at each cutoff
-/

noncomputable section
namespace KS.Tile
open Trial Block MeasureTheory Transport Real

variable {N T n i k i₀ : ℕ} [NeZero N] [NeZero T] {M : Model N} {μ ρ A c b : ℝ}
    {v : ℕ → Jets} {S : Schedule}

def kept (N T : ℕ) [NeZero N] [NeZero T] (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k)
    (c b : ℝ) : Set (States N T n) :=
  let R := Route.canonical N T hi hi' hk
  R.passes (R.cuts c b) (R.J+1)

theorem kept_measurable (N T : ℕ) [NeZero N] [NeZero T] (hi : i ≤ n)
    (hi' : 5 ≤ i) (hk : 0 < k) (c b : ℝ) : MeasurableSet (kept N T hi hi' hk c b) :=
  Route.passes_measurable _ _ _

theorem Rules.last (h : Rules M T k i₀ μ ρ v c b A) (ha : 0 ≤ A)
    (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k) (h₀ : i₀ ≤ i) :
    Ratio (residual N i A)
      ((((M.lattice T).laws n).μ.restrict (kept N T hi hi' hk c b)).map (Binary.endpoint N T n i))
      (Trial.raw N T μ ρ i (width N i c) (v (n-i))) := by
  let R := Route.canonical N T hi hi' hk
  have ht : (R.L R.J).i = i := Route.last_level hi hk
  have he := (h.steps R (Route.canonical_full N T hi hi' hk) (h₀.trans_eq ht.symm)).stopped ha
    (le_refl R.J)
  rw [Route.fee,Route.stopped,Route.trial,R.cuts_last,ht] at he
  exact he

theorem Rules.endpoint (h : Rules M T k i₀ μ ρ v c b A) (ha : 0 ≤ A) (hm : 0 < μ)
    (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k) (h₀ : i₀ ≤ i) :
    Transport.Endpoint ((M.lattice T).laws n).μ (kept N T hi hi' hk c b)
      (Binary.endpoint N T n i) (base N T i)
      (weight μ ρ i (support _ _ (width N i c)) (v (n-i))) (residual N i A) := by
  letI := ((M.lattice T).laws n).prob
  letI := raw_finite N T hm ρ i (width N i c) (v (n-i))
  exact (h.last ha hi hi' hk h₀).endpoint (by unfold residual; positivity)
    (raw_density _ _ hm _ _ _ _) (Binary.measurable_endpoint _ _ _ _) (kept_measurable _ _ _ _ _ _ _)

theorem Rules.failure {F : Interaction S} (h : Rules M T k i₀ S.μ ρ F.atRatio c b A)
    (hf : F.Regular) (hk : 0 < k) (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b) (ha : 0 ≤ A) :
    ∃ q y : ℝ, 0 < q ∧ ∀ (i n : ℕ) (hi : i ≤ n) (hi' : 5 ≤ i), i₀ ≤ i →
      y ≤ level N i →
      ((M.lattice T).laws n).μ.real (kept N T hi hi' hk c b)ᶜ ≤ rare q (level N i) := by
  obtain ⟨q,y,hq,hh⟩ := M.uniform_history T hk F hf hr hc b ha
  refine ⟨q,y,hq,fun i n hi hi' h₀ hy => ?_⟩
  letI := ((M.lattice T).laws n).prob
  let R := Route.canonical N T hi hi' hk
  have ht : (R.L R.J).i = i := Route.last_level hi hk
  have he := Route.terminal N T hi hi' hk
  have hm := (h.steps R (Route.canonical_full N T hi hi' hk)
    (h₀.trans_eq ht.symm)).matching S.positive ha
  exact (hh n R _ (hy.trans_eq he.symm) (R.cuts_window hc hb) hm).trans_eq (congrArg (rare q) he)

theorem mass_of_rare {X : Type} [MeasurableSpace X] {ξ : Measure X} [IsProbabilityMeasure ξ]
    {s : Set X} {q x : ℝ} (hq : 0 < q) (hs : MeasurableSet s) (h : ξ.real sᶜ ≤ rare q x) :
    ξ s ≠ 0 := by
  have hm := measureReal_add_measureReal_compl (μ := ξ) hs
  rw [measureReal_univ_eq_one] at hm
  have hr : rare q x < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hq)
    (exp_pos _))
  intro hz
  rw [measureReal_def,hz,ENNReal.toReal_zero,zero_add] at hm
  exact (h.trans_lt hr).ne hm

end KS.Tile
