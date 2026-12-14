import KSRefinement.TrialCoefficients

/-!
# The regular trial weight and its transfer to the exact measures

The two terminal weights use the same regular support and the actual
action (2). Neither a test functional nor its Lipschitz estimate is
required as extra data. The shell error, normalization and history
inputs are still explicit.
-/

noncomputable section
namespace KS.Trial
open Block Iteration Real MeasureTheory

variable {N T : ℕ} [NeZero N] [NeZero T] {P : Parameters}
  {S : Schedule} {A : Interaction S} {n m i j : ℕ} {ρ : ℝ}

abbrev States (N T i : ℕ) := SpaceTime (N*2^i) (T*2^i)

structure ShellPair (N T : ℕ) [NeZero N] [NeZero T] (P : Parameters)
    (A : Interaction S) (ρ : ℝ) (n m i : ℕ) where
  left : ShellApprox (States N T i) P.A (level N i)
  right : ShellApprox (States N T i) P.A (level N i)
  support : States N T i → ℝ
  nonneg : ∀ u, 0 ≤ support u
  first : ∀ u, left.trial u = support u * exp (logDensity S.μ ρ i u (A.atRatio (n-i)))
  second : ∀ u, right.trial u = support u * exp (logDensity S.μ ρ i u (A.atRatio (m-i)))

theorem depth_level (N : ℕ) {k l : ℕ} (h : n = i + k*l) :
    (l:ℝ) * log ((2:ℝ)^k) = level N n - level N i := by
  rw [h,level,level,log_pow]
  push_cast
  ring

def ShellPair.evaluate (W : ShellPair N T P A ρ n m i)
    (ha : A.Regular) (hk : S.k = P.k) (hr : 0 < ρ)
    (hc : volumeCost N T S.positive ρ ≤ P.A) (hm : n ≤ m) (hg : Grouped P.k n i) :
    Evaluation (A.coefficients ha hk) (n,m) (level N n) (level N i) (States N T i) where
  left := W.left
  right := W.right
  depth := hg.choose
  depth_eq := depth_level N hg.choose_spec
  support := W.support
  support_nonneg := W.nonneg
  test u v := logDensity S.μ ρ i u (A.decode ha hk v)
  lipschitz u v w R hr' hv := by
    refine (sensitivity S.positive hr i u _ _ ?_).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (exp_pos _).le) hr')
    intro d
    rw [A.decode_sub]
    exact hv d
  left_formula u := by rw [A.decode_left ha hk m hg.choose_spec,W.first]
  right_formula u := by rw [A.decode_right ha hk hm hg.choose_spec,W.second]

/-- A specification of the probability inputs for the actual trial
action. The two endpoint maps have a common target lattice. -/
structure History (D : Lattice N T) (γ : List Wilson.Rectangle)
    (P : Parameters) (A : Interaction S) (ρ : ℝ) (n m i j : ℕ) where
  p : States N T n → States N T i
  q : States N T m → States N T i
  hp : Measurable p
  hq : Measurable q
  left : BoardLaw ((D.family γ).μ n) P (level N i)
  right : BoardLaw ((D.family γ).μ m) P (level N i)
  shell : ShellPair N T P A ρ n m i
  reference : Measure (States N T i)
  norm₁ : Comparison.NormalizedDensity ((left.regular ((D.family γ).prob n)).law.map p)
    reference shell.left.density
  norm₂ : Comparison.NormalizedDensity ((right.regular ((D.family γ).prob m)).law.map q)
    reference shell.right.density
  first : Reconstructed D γ P n i j p
  second : Reconstructed D γ P m i j q

def History.coupled {D : Lattice N T} {γ : List Wilson.Rectangle}
    (W : History D γ P A ρ n m i j)
    (ha : A.Regular) (hk : S.k = P.k) (hr : 0 < ρ)
    (hc : volumeCost N T S.positive ρ ≤ P.A) (hm : n ≤ m) (hg : Grouped P.k n i) :
    CoupledPair D γ (A.coefficients ha hk) n m i j :=
  ⟨W.p,W.q,W.hp,W.hq,W.left,W.right,W.shell.evaluate ha hk hr hc hm hg,W.reference,
    W.norm₁,W.norm₂,W.first,W.second⟩

end KS.Trial
