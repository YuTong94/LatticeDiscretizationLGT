import KSRefinement.SharpHistory
import KSRefinement.PhysicalGrid

/-!
# Conditioned laws and the physical first-failure estimate

Depth zero counts as a test even if no blocking is done. Only the first
test on a strictly shorter preliminary group uses the larger constant.
The comparison and first-failure bounds use the same cutoff choices.
The event below uses the periodic lift of the *original* field.
-/

noncomputable section
namespace KS.Paper
open Tile Trial Real Filter

variable {N T i n k : ℕ} [NeZero N] [NeZero T]

def historyCut (N n i : ℕ) (hk : 0 < k) (c b : ℝ) (j : ℕ) : ℝ :=
  let a := if j = 0 ∧ 0 < Route.depth n i hk ∧ n < Route.atStep n i hk 1 + k then b else c
  a * ((N:ℝ) * 2 ^ Route.atStep n i hk j) ^ (-(49 / 50 : ℝ))

/-- A violation at *some* tested scale, spatial or temporal plaquette.
The weak inequality includes points on the boundary of the open set. -/
def historyFailure (N T n i : ℕ) [NeZero N] [NeZero T] (hk : 0 < k)
    (c b : ℝ) : Set (States N T n) :=
  {U | ∃ j ≤ Route.depth n i hk, ∃ x a d,
    historyCut N n i hk c b j ≤
      Axial.cost (Axial.face (Binary.raw^[n-Route.atStep n i hk j] (Grid.lift U)) x a d)}

omit [NeZero T] in
theorem historyCut_eq (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k) (c b : ℝ) (j : ℕ) :
    historyCut N n i hk c b j = (Route.canonical N T hi hi' hk).cuts c b j := by
  have hw (l : ℕ) (a : ℝ) : width N l a = a * ((N:ℝ) * 2 ^ l) ^ (-(49 / 50 : ℝ)) := by
    have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    rw [width,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,cutoff_eq _ (by positivity)]
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · rw [Route.cuts_zero,hw]
    simp only [historyCut,true_and,Route.firstFactor,Route.canonical,Route.atStep,ite_true]
    rfl
  rw [Route.cuts_pos _ _ _ hj,hw]
  simp only [historyCut,hj.ne',false_and,ite_false]
  rfl

theorem historyFailure_eq (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k) (c b : ℝ) :
    historyFailure N T n i hk c b = (kept N T hi hi' hk c b)ᶜ := by
  let R := Route.canonical N T hi hi' hk
  ext U
  change (∃ j ≤ R.J, ∃ x a d, _) ↔ U ∉ R.passes (R.cuts c b) (R.J+1)
  simp only [Route.passes,Set.mem_iInter,Finset.mem_range,Nat.lt_succ_iff,
    Layout.regular,Set.mem_preimage,good,Set.mem_ofPred_eq,not_forall,not_lt,exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [Layout.V_eq _ (R.upper hj),historyCut_eq hi hi' hk c b j (T := T)]
  rfl

section ComparisonOnRegularHistories
open MeasureTheory ProbabilityTheory
variable (p : PhysicalParameters N)

/-- Condition the original law on all the open plaquette tests before
applying the prescribed endpoint map. -/
def regularLaw (T : ℕ) [NeZero T] (hk : 0 < k) (α α₀ : ℝ) (n i : ℕ) :=
  (cond ((p.model.lattice T).laws n).μ (historyFailure N T n i hk α α₀)ᶜ).map
    (Binary.endpoint N T n i)

private theorem regularLaw_eq (T : ℕ) [NeZero T] (hk : 0 < k) (α α₀ : ℝ)
    {n i : ℕ} (hi : i ≤ n) (hi' : 5 ≤ i) :
    regularLaw p T hk α α₀ n i = p.model.conditioned T hi hi' hk α α₀ := by
  rw [regularLaw,historyFailure_eq hi hi',compl_compl]
  rfl

private theorem volume_bound {L a b A C : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hC : 0 < C) :
    4 * logCost A C (log (L/a)) (log (L/b)) ≤
      4*A*(1/L^2 + C*L^4) * (b^2 + 1/b^4 * (a/b)^(1/8:ℝ)) := by
  have h₁ : exp (-2*log (L/b)) = 1/L^2 * b^2 := by
    rw [neg_mul,exp_neg,show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_natCast_mul,exp_log (by positivity)]
    field_simp
  have h₂ : exp (4*log (L/b) - (log (L/a)-log (L/b))/8) =
      L^4 * (1/b^4 * (a/b)^(1/8:ℝ)) := by
    have hlog : log (L/a)-log (L/b) = -log (a/b) := by
      rw [log_div hL.ne' ha.ne',log_div hL.ne' hb.ne',log_div ha.ne' hb.ne']
      ring
    rw [hlog,neg_div,sub_neg_eq_add,exp_add,show (4:ℝ) = ↑(4:ℕ) by norm_num,
      exp_natCast_mul,exp_log (by positivity),rpow_def_of_pos (by positivity : 0 < a/b),
      show log (a/b)/8 = log (a/b)*(1/8) by ring,div_pow]
    ring
  rw [logCost,h₁,h₂,← mul_assoc,mul_assoc (4*A)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₃ : 0 ≤ 1/L^2 * (1/b^4 * (a/b)^(1/8:ℝ)) := by positivity
  have h₄ : 0 ≤ C*L^4 * b^2 := by positivity
  linarith only [h₃,h₄]

/-- The conditioned comparison and the failure estimate hold with
the same grouping and preliminary cutoff. Both the constant in
the bound and the lower threshold on the output level i are uniform in
the number of groups from n down to i and the arbitrary finer level m. -/
theorem regular_comparison :
    ∀ᶠ T : ℕ in atTop, ∃ _hT : NeZero T, ∀ k₀ : ℕ, ∃ (k : ℕ) (hk : 0 < k),
      k₀ ≤ k ∧ ∀ α : ℝ, 0 < α → ∃ α₀ C q : ℝ, α ≤ α₀ ∧ 0 < C ∧ 0 < q ∧
        ∀ᶠ i : ℕ in atTop,
          (∀ n ≥ i, let μ := ((p.model.lattice T).laws n).μ
                    let E := historyFailure N T n i hk α α₀
                    MeasurableSet E ∧ 0 < μ.real Eᶜ ∧
                    IsProbabilityMeasure (regularLaw p T hk α α₀ n i) ∧
                    μ.real E ≤ exp (-q * ((N:ℝ)*2^i) ^ (1/50:ℝ))) ∧
          ∀ n m : ℕ, Grouped k n i → n ≤ m →
            let a := p.a₀ / 2^n
            let b := p.a₀ / 2^i
            Comparison.tv (regularLaw p T hk α α₀ n i) (regularLaw p T hk α α₀ m i) ≤
              C * (b^2 + 1/b^4 * (a/b)^(1/8:ℝ)) := by
  filter_upwards [p.short_eventually] with T hT
  let : NeZero T := ⟨hT.1.ne'⟩
  refine ⟨inferInstance,fun k₀ => ?_⟩
  obtain ⟨R,hk⟩ := p.trajectory_exists hT.2 k₀
  refine ⟨R.S.k,R.S.steps,hk,fun α hα => ?_⟩
  obtain ⟨i₀,A,hA,hr⟩ := R.rules hα
  obtain ⟨C,_,y,hC,_,ht⟩ := Model.grid_tv_regular R.evolution.regular hr
    (mul_pos p.coupling_pos p.length_pos) hα (R.width_ge hα) hA
  obtain ⟨q,hq,hf⟩ := R.failure_full hα
  have hL := p.length_pos
  have ha := p.spacing_pos
  refine ⟨R.width α,4*(1+A)*(1/p.L^2+C*p.L^4),q,R.width_ge hα,by positivity,hq,?_⟩
  filter_upwards [hf,eventually_ge_atTop 5,eventually_ge_atTop i₀,
    (level_top N).eventually (eventually_ge_atTop y)] with i hfail hi' h₀ hy
  constructor
  · intro n hn μ E
    have hme : MeasurableSet E := by
      rw [show E = _ from historyFailure_eq hn hi' R.S.steps α (R.width α)]
      exact (kept_measurable ..).compl
    have hm : μ.real E ≤ exp (-q * ((N:ℝ)*2^i) ^ (1/50:ℝ)) := by
      rw [show E = _ from historyFailure_eq hn hi' R.S.steps α (R.width α)]
      exact hfail n hn hi'
    let : IsProbabilityMeasure μ := ((p.model.lattice T).laws n).prob
    have hpos : 0 < μ.real Eᶜ := by
      have hsum := measureReal_add_measureReal_compl (μ := μ) hme
      rw [probReal_univ] at hsum
      have hN : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
      have hlt : μ.real E < 1 := hm.trans_lt (exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hq) (by positivity)))
      linarith
    have hnz : μ Eᶜ ≠ 0 := by
      intro h
      simp [measureReal_def,h] at hpos
    let := cond_isProbabilityMeasure hnz
    refine ⟨hme,hpos,?_,hm⟩
    change IsProbabilityMeasure ((cond μ Eᶜ).map (Binary.endpoint N T n i))
    exact (Measure.isProbabilityMeasure_map_iff (Binary.measurable_endpoint ..).aemeasurable).2 inferInstance
  · intro n m hn hm a b
    rw [regularLaw_eq p T _ _ _ hn.le hi',regularLaw_eq p T _ _ _ (hn.le.trans hm) hi']
    refine (ht i hi' h₀ hy n m hn hm).1.trans ?_
    rw [level_physical N n hL ha p.grid,level_physical N i hL ha p.grid]
    exact volume_bound hL (div_pos ha (by positivity)) (div_pos ha (by positivity))
      (by positivity) hC

end ComparisonOnRegularHistories

/-- The constant in the exponent and the terminal threshold are fixed
before *both* dyadic levels. The group size can be arbitrarily large. -/
theorem R4 (p : PhysicalParameters N) :
    ∀ᶠ T : ℕ in atTop, ∃ _hT : NeZero T, ∀ k₀ : ℕ, ∃ (k : ℕ) (hk : 0 < k),
      k₀ ≤ k ∧ ∀ c : ℝ, 0 < c → ∃ b q : ℝ, c ≤ b ∧ 0 < q ∧
        ∀ᶠ i : ℕ in atTop, ∀ n ≥ i,
          ((p.model.lattice T).laws n).μ.real (historyFailure N T n i hk c b) ≤
            exp (-q * ((N:ℝ)*2^i) ^ (1 / 50 : ℝ)) := by
  filter_upwards [regular_comparison p] with T hT
  obtain ⟨inst,h⟩ := hT
  refine ⟨inst,fun k₀ => ?_⟩
  obtain ⟨k,hk,hl,H⟩ := h k₀
  refine ⟨k,hk,hl,fun c hc => ?_⟩
  obtain ⟨b,_,q,hb,_,hq,hf⟩ := H c hc
  refine ⟨b,q,hb,hq,?_⟩
  filter_upwards [hf] with i hi
  exact fun n hn => (hi.1 n hn).2.2.2

end KS.Paper
