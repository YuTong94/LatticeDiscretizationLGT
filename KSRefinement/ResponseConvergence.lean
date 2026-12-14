import KSRefinement.Interpolation
import KSRefinement.SpatialRefinement

/-!
# Alternative proof of (P) from §11

The interpolation compares the regular pushforwards of the very maps used
in the two reconstructions. After removing both regularity restrictions,
the balance of §10 can be applied unchanged.
-/

noncomputable section
namespace KS
open MeasureTheory Filter Real

variable {N T : ℕ} [NeZero N] [NeZero T] {P : Parameters}
  {D : Lattice N T} {γ : List Wilson.Rectangle}

structure ResponsePair (D : Lattice N T) (γ : List Wilson.Rectangle) (P : Parameters)
    (n m i j : ℕ) where
  p : (D.family γ).Ω n → (D.family γ).Ω i
  q : (D.family γ).Ω m → (D.family γ).Ω i
  hp : Measurable p
  hq : Measurable q
  left : BoardLaw ((D.family γ).μ n) P (level N i)
  right : BoardLaw ((D.family γ).μ m) P (level N i)
  interpolation : Nonempty (Response.Interpolation (Y := (D.family γ).Ω i) P.A
    (exp (-(level N n))) (exp (-(level N i)))
    ((left.regular ((D.family γ).prob n)).law.map p)
    ((right.regular ((D.family γ).prob m)).law.map q))
  first : Reconstructed D γ P n i j p
  second : Reconstructed D γ P m i j q

private def factor (P : Parameters) := 7 * ((2:ℝ)^P.k)^5

private theorem cover_response {x y : ℝ} (P : Parameters) (hl : x/64 ≤ y) :
    7 * (P.A * ((2:ℝ)^P.k)^5) * (exp (-x))^(31/512:ℝ) ≤
    4 * logCost P.A (factor P) x y := by
  have ha := zero_lt_one.trans_le P.hA
  have hb : 0 < factor P := by unfold factor; positivity
  rw [← Real.exp_mul]
  have he := exp_le_exp.mpr (show -x * (31/512) ≤ 4*y - (x-y)/8 by linarith)
  calc
    _ = P.A * factor P * exp (-x * (31/512)) := by unfold factor; ring
    _ ≤ P.A * factor P * exp (4*y - (x-y)/8) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by
      unfold logCost
      rw [mul_assoc P.A]
      refine le_trans ?_ (le_mul_of_one_le_left ?_ (by norm_num : (1:ℝ) ≤ 4))
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) ha.le
      · positivity

def ResponsePair.atScales {n m i j : ℕ} {t : ℝ} (r : ResponsePair D γ P n m i j)
    (ht : TailBound P t) (hy : t ≤ level N i) (hx : log 2 ≤ level N n)
    (hl : level N n / 64 ≤ level N i)
    (hu : level N i < level N n / 64 + P.k * log 2) :
    ComparisonAt (D.family γ) N P (factor P) n m i j := by
  refine ⟨r.p, r.q, r.hp, r.hq, ?_, r.first.observable, r.second.observable⟩
  let L := r.left.regular ((D.family γ).prob n)
  let R := r.right.regular ((D.family γ).prob m)
  letI := (D.family γ).prob n
  letI := (D.family γ).prob m
  letI := L.prob
  letI := R.prob
  obtain ⟨hb,hb',ha⟩ := Response.grid_bounds hx hl hu
  obtain ⟨I⟩ := r.interpolation
  have htv := I.tv (zero_le_one.trans P.hA) (exp_pos _) ha
    (one_le_pow₀ (by norm_num)) hb hb'
  apply (Comparison.tv_le_regular r.hp r.hq L.measurable R.measurable
    L.conditional R.conditional).trans
  exact (add_le_add (add_le_add (htv.trans (cover_response P hl))
    (ht.2 _ _ hy L.failures)) (ht.2 _ _ hy R.failures)).trans_eq (by unfold lawCost; ring)

/-- This route uses the estimates on interpolating actions, with no input
comparing the two endpoint effective actions or correlations directly. -/
structure ResponseConstruction (D : Lattice N T) (γ : List Wilson.Rectangle) where
  P : Parameters
  large : 2 ≤ P.A
  supply : ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ i j,
    Grouped P.k n i → Grouped P.k i j →
    Scales (level N n) (level N i) (level N j) P.K P.T →
    level N i < level N n / 64 + P.k * log 2 →
    Nonempty (ResponsePair D γ P n m i j)

theorem response_convergence (W : ResponseConstruction D γ) :
    ∃ B : ℝ, Conclusion N (D.family γ).correlation B W.P.c := by
  apply convergence_of_comparison (show 0 < factor W.P by unfold factor; positivity) W.large
  intro t ht
  filter_upwards [W.supply, (level_top N).eventually (eventually_ge_atTop (log 2))]
    with n hs hx m hnm i j hi hj h hr hy
  exact (hs m hnm i j hi hj h hr).map (fun r => r.atScales ht hy hx h.coarse hr)

theorem Model.response_refinement (M : Model N) (T : ℕ) [NeZero T] (γ : List Wilson.Rectangle)
    (W : ResponseConstruction (M.lattice T) γ) :
    RefinementBound (M.correlation γ) M.L M.a₀ := by
  have he : M.correlation γ = ((M.lattice T).family γ).correlation := funext (M.euclidean T γ)
  obtain ⟨_,h⟩ := response_convergence W
  rw [he]
  exact h.refinement M.length_pos M.spacing_pos M.grid

end KS
