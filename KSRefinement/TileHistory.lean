import KSRefinement.TileRoute

/-!
# A concrete route to the history bound (R4)

The events, energy, level ratios and counts used by the probability
argument are fixed here. The two analytic inputs are the earlier
exponential moments and the reflection estimates for the actual tiles.
-/

noncomputable section
namespace KS.Tile
open Chessboard Grid Trial MeasureTheory Real

namespace Route
variable {N T n k : ℕ} [NeZero N] [NeZero T] (R : Route N T n k)
  (μ : Measure (States N T n)) (d : ℕ → ℝ)

structure Reflections : Prop where
  single : ∀ j ≤ R.J, ∀ a, Reflection.Board (fine μ (R.tiles d j a))
  mixed : ∀ j ≤ R.J, ∀ a i, i < j+1-200 → ∀ b t,
    Nonempty (Grouping μ (R.tiles d j a) (R.tiles d i b) t)

structure Moments (B : Budget) : Prop where
  window : k*200 ≤ B.D
  positive : ∀ j, 0 < d j
  cutoff : ∀ j ≤ R.J, B.cutoff * scale (R.side j) / R.side j ≤ d j
  estimate : ∀ j ≤ R.J-200, (R.L j).Moment μ B (R.before d j)

variable {R μ d} {B : Budget} {P : Parameters}

structure Sufficient (B : Budget) (P : Parameters) (x : ℝ) : Prop where
  tail : ∃ t, TailBound P t ∧ t ≤ x
  large : ∀ y, exp x ≤ y → B.Large P.c y

theorem sufficient (B : Budget) (P : Parameters) : ∃ x, ∀ z ≥ x, Sufficient B P z := by
  obtain ⟨t,ht⟩ := terminal_threshold P
  obtain ⟨y,hy⟩ := B.threshold P.hc
  refine ⟨max t y,fun z hz => ⟨⟨t,ht,(le_max_left _ _).trans hz⟩,fun w hw => hy w ?_⟩⟩
  exact ((le_max_right t y).trans hz).trans
    ((le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp z)).trans hw)

def final (R : Route N T n k) := level N (R.L R.J).i

variable [IsFiniteMeasure μ]

def Moments.regular (h : R.Moments μ d B) (hq : P.c ≤ B.gain)
    (hs : Sufficient B P R.final) (j : ℕ) (hj : j ≤ R.J) (a : Fin 8) :
    RegularMoment μ (allTiles (R.tiles d j a) \ old (R.tiles d) (j+1-200))
      (8*R.m j) (-4 * (P.c * scale (R.side j))) := by
  have hw := R.span (i := j-200) (by omega) hj
  have hD : (R.L (j-200)).i - (R.L j).i ≤ B.D := by
    have hh := (Nat.mul_le_mul_left k (show j-(j-200) ≤ 200 by omega)).trans h.window
    omega
  have hl : B.Large P.c (R.L j).side :=
    hs.large _ ((R.exponential R.J).symm.le.trans (R.lower hj))
  have hsub : (allTiles (R.tiles d j a) \ old (R.tiles d) (j+1-200)) ⊆ R.before d (j-200) := by
    refine Set.Subset.trans ?_ (R.outside_old d h.positive j)
    intro U hU
    exact hU.2
  exact (R.L j).regularMoment (M := R.L (j-200)) (B := B) (μ := μ) (n := n)
    (d := d j) (A := allTiles (R.tiles d j a) \ old (R.tiles d) (j+1-200))
    (G := R.before d (j-200)) hw.1 (R.upper (by omega)) hD (h.estimate (j-200) (by omega))
    hsub
    (((R.L j).all_measurable n (d j) a).diff (R.old_measurable d (j+1-200))) a
    Set.sdiff_subset (h.cutoff j hj) hq hl

def boards (hm : R.Moments μ d B) (hr : R.Reflections μ d)
    (hc : (T:ℝ) ≤ P.A * 8^3 * N) (hq : P.c ≤ B.gain) (hs : Sufficient B P R.final) :
    BoardHistory μ P.c P.A (exp R.final) (R.passes d (R.J+1))ᶜ where
  J := R.J
  n := R.side
  m := R.m
  tiles := R.tiles d
  final := R.exponential _
  counts j _ := ⟨R.positive j,R.counts hc j⟩
  ratio := R.ratio
  board := hr.single
  group := hr.mixed
  regular := hm.regular hq hs
  cover := (R.old_eq d hm.positive _).symm.subset

def law (hm : R.Moments μ d B) (hr : R.Reflections μ d)
    (hc : (T:ℝ) ≤ P.A * 8^3 * N) (hq : P.c ≤ B.gain) (hs : Sufficient B P R.final) :
    BoardLaw μ P R.final where
  event := R.passes d (R.J+1)
  measurable := R.passes_measurable _ _
  t := hs.tail.choose
  threshold := hs.tail.choose_spec.1
  fine := hs.tail.choose_spec.2
  boards := boards hm hr hc hq hs

omit [IsFiniteMeasure μ] in
theorem R4 [IsProbabilityMeasure μ] (hm : R.Moments μ d B) (hr : R.Reflections μ d)
    (hc : (T:ℝ) ≤ P.A * 8^3 * N) (hq : P.c ≤ B.gain) (hs : Sufficient B P R.final) :
    μ.real (R.passes d (R.J+1))ᶜ ≤ rare P.c R.final := by
  obtain ⟨t,ht,he⟩ := hs.tail
  exact ht.2 _ _ he (boards hm hr hc hq hs).history

end Route
end KS.Tile
