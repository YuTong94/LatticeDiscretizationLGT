import KSRefinement.SharpHistory

/-!
# The physical first-failure estimate in plaquette variables

Depth zero counts as a test even if no blocking is done. Only the first
test on a strictly shorter preliminary group uses the larger constant.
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
    simp only [historyCut,true_and,Route.firstFactor,Route.canonical,Route.atStep,if_true]
  rw [Route.cuts_pos _ _ _ hj,hw]
  simp only [historyCut,hj.ne',false_and,if_false]
  rfl

theorem historyFailure_eq (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k) (c b : ℝ) :
    historyFailure N T n i hk c b = (kept N T hi hi' hk c b)ᶜ := by
  let R := Route.canonical N T hi hi' hk
  ext U
  change (∃ j ≤ R.J, ∃ x a d, _) ↔ U ∉ R.passes (R.cuts c b) (R.J+1)
  simp only [Route.passes,Set.mem_iInter,Finset.mem_range,Nat.lt_succ_iff,
    Layout.regular,Set.mem_preimage,good,Set.mem_setOf_eq,not_forall,not_lt,exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [Layout.V_eq _ (R.upper hj),historyCut_eq hi hi' hk c b j (T := T)]
  rfl

/-- The constant in the exponent and the terminal threshold are fixed
before *both* dyadic levels. The group size can be arbitrarily large. -/
theorem R4 (p : PhysicalParameters N) :
    ∀ᶠ T : ℕ in atTop, ∃ _hT : NeZero T, ∀ k₀ : ℕ, ∃ (k : ℕ) (hk : 0 < k),
      k₀ ≤ k ∧ ∀ c : ℝ, 0 < c → ∃ b q : ℝ, c ≤ b ∧ 0 < q ∧
        ∀ᶠ i : ℕ in atTop, ∀ n ≥ i,
          ((p.model.lattice T).laws n).μ.real (historyFailure N T n i hk c b) ≤
            exp (-q * ((N:ℝ)*2^i) ^ (1 / 50 : ℝ)) := by
  filter_upwards [p.short_eventually] with T hT
  letI : NeZero T := ⟨hT.1.ne'⟩
  refine ⟨inferInstance,fun k₀ => ?_⟩
  obtain ⟨R,hk⟩ := p.trajectory_exists hT.2 k₀
  refine ⟨R.S.k,R.S.steps,hk,fun c hc => ?_⟩
  obtain ⟨q,hq,hh⟩ := R.failure_full hc
  refine ⟨R.width c,q,R.width_ge hc,hq,?_⟩
  filter_upwards [eventually_ge_atTop 5,hh] with i hi' h
  intro n hi
  rw [historyFailure_eq hi hi']
  exact h n hi hi'

end KS.Paper
