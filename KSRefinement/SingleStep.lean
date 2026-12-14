import KSRefinement.CanonicalSchedule

/-!
# Three tests on individual grids

The initial estimate is required only on the two microscopic domains.
In the preliminary estimate the input has ratio one. In a full step
the logarithm r of the incoming ratio is arbitrary. Neither the full
step nor the preliminary one mentions a stopped history.
-/

noncomputable section
namespace KS.Tile
open Transport Trial Block Real

variable {N T n k i₀ : ℕ} [NeZero N] [NeZero T] {M : Model N} {μ ρ c b A : ℝ}
  {v : ℕ → Jets}

def residual (N i : ℕ) (A : ℝ) := A/2 * exp (-2 * level N i)

def initial (M : Model N) (T n : ℕ) [NeZero T] (μ ρ : ℝ)
    (v : ℕ → Jets) (c A : ℝ) :=
  Ratio (residual N n A)
    (((M.lattice T).laws n).μ.restrict (support _ _ (width N n c)))
    (Trial.raw N T μ ρ n (width N n c) (v 0))

def integrate (N T : ℕ) [NeZero N] [NeZero T] (i j r : ℕ) (μ ρ : ℝ)
    (v : ℕ → Jets) (b c A : ℝ) :=
  Ratio (residual N i A)
    (forward N T i j (width N j c) (Trial.raw N T μ ρ i (width N i b) (v r)))
    (Trial.raw N T μ ρ j (width N j c) (v (r+(i-j))))

structure Rules (M : Model N) (T k i₀ : ℕ) [NeZero T]
    (μ ρ : ℝ) (v : ℕ → Jets) (c b A : ℝ) : Prop where
  seed : ∀ n ≥ i₀, ∀ a, a = c ∨ a = b → initial M T n μ ρ v a A
  first : ∀ i j, i₀ ≤ j → j < i → i < j+k → integrate N T i j 0 μ ρ v b c A
  full : ∀ j ≥ i₀, ∀ r, integrate N T (j+k) j r μ ρ v c c A

theorem Rules.normal (h : Rules M T k i₀ μ ρ v c b A)
    {i j : ℕ} (hj : i₀ ≤ j) (he : i = j+k) (r : ℕ) :
    integrate N T i j r μ ρ v c c A := he.symm ▸ h.full j hj r

theorem Rules.steps (h : Rules M T k i₀ μ ρ v c b A)
    (R : Route N T n k) (hf : R.FullAfterFirst) (hi : i₀ ≤ (R.L R.J).i) :
    R.Steps ((M.lattice T).laws n).μ μ ρ v (R.cuts c b) A := by
  constructor
  · rw [Route.fee,R.start,R.cuts_zero]
    exact h.seed n (hi.trans (R.upper le_rfl)) _ (R.factor c b)
  intro j hj
  obtain ⟨hlt,hle⟩ := R.stride j hj
  have hu := R.upper (by omega : j ≤ R.J)
  have hl := hi.trans (R.span hj le_rfl).1
  have hd : n-(R.L (j+1)).i = n-(R.L j).i + ((R.L j).i-(R.L (j+1)).i) := by omega
  rw [Route.trial,Route.trial,R.cuts_pos c b (Nat.succ_pos j),hd]
  rcases hle.eq_or_lt with he|he
  · rw [R.full_cut c b he]
    exact h.normal hl he _
  obtain ⟨hn,hb⟩ := R.short_cut c b hj he hf
  rw [show R.cuts c b j = width N (R.L j).i b by rw [hn,hb]]
  have hz : n-(R.L j).i = 0 := by omega
  rw [hz]
  exact h.first _ _ hl hlt he

end KS.Tile
