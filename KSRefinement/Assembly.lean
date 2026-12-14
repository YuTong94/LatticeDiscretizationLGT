import KSRefinement.JetPair
import KSRefinement.Parseval
import KSRefinement.Reconstructed

/-!
# From single-step inputs and couplings to the spectral conclusion

The new entry point builds Estimates, including its coefficient system,
and HeatDiagonal. The two shell constructions and the analytic hypotheses
in the structures below must still be supplied for a concrete Hamiltonian.
-/
noncomputable section
namespace KS
open Filter Topology Real MeasureTheory

variable {N T : ℕ} [NeZero N] [NeZero T] {P : Parameters}

def JetPair.coefficients {J : JetData ((ℕ × ℕ) × Bool)} (h : JetPair J)
    (hr : J.s = (2:ℝ)^P.k) : Coefficients P := by
  unfold Coefficients
  rw [← hr]
  exact h.comparison

/-- Both comparisons must use the same maps. The regular laws are
conditionings constructed from the indicated tilings in the original measure. -/
structure CoupledPair (D : Lattice N T) (γ : List Wilson.Rectangle)
    (H : Coefficients P) (n m i j : ℕ) where
  p : (D.family γ).Ω n → (D.family γ).Ω i
  q : (D.family γ).Ω m → (D.family γ).Ω i
  hp : Measurable p
  hq : Measurable q
  left : BoardLaw ((D.family γ).μ n) P (level N i)
  right : BoardLaw ((D.family γ).μ m) P (level N i)
  eval : Evaluation H (n,m) (level N n) (level N i) ((D.family γ).Ω i)
  reference : Measure ((D.family γ).Ω i)
  norm₁ : Comparison.NormalizedDensity ((left.regular ((D.family γ).prob n)).law.map p)
    reference eval.left.density
  norm₂ : Comparison.NormalizedDensity ((right.regular ((D.family γ).prob m)).law.map q)
    reference eval.right.density
  first : Reconstructed D γ P n i j p
  second : Reconstructed D γ P m i j q

def CoupledPair.pair {D : Lattice N T} {γ : List Wilson.Rectangle}
    {H : Coefficients P} {n m i j : ℕ} (r : CoupledPair D γ H n m i j) :
    PairData (D.family γ) N H n m i j :=
  ⟨r.p, r.q, r.hp, r.hq,
    ⟨r.left.regular ((D.family γ).prob n), r.right.regular ((D.family γ).prob m),
      r.eval, r.reference, r.norm₁, r.norm₂⟩, r.first.observable, r.second.observable⟩

structure Construction (D : Lattice N T) (γ : List Wilson.Rectangle) where
  param : Parameters
  large : 2 ≤ param.A
  J : JetData ((ℕ × ℕ) × Bool)
  pair : JetPair J
  ratio : J.s = (2:ℝ)^param.k
  supply : ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ i j,
    Grouped param.k n i → Grouped param.k i j →
    Scales (level N n) (level N i) (level N j) param.K param.T →
    Nonempty (CoupledPair D γ (pair.coefficients (P := param) ratio) n m i j)

def Construction.estimates {D : Lattice N T} {γ : List Wilson.Rectangle}
    (W : Construction D γ) : Estimates (D.family γ) N where
  P := W.param
  large_A := W.large
  H := W.pair.coefficients W.ratio
  supply := by
    filter_upwards [W.supply] with n hn
    intro m hm i j hni hij scales
    exact (hn m hm i j hni hij scales).map CoupledPair.pair

/-- Equal-time normalized spectral sums on the dyadic family. -/
theorem assembled_P (D : Lattice N T) (γ : List Wilson.Rectangle)
    (L : ℝ) (hL : 0 < L) (hgrid : L / D.a₀ = (N : ℝ))
    (β : ℝ) (S : ∀ j : ℕ, SpectralData (N * 2^j))
    (heat : ∀ n, HeatFactorization (S n) β (D.laws n)) (W : Construction D γ) :
    let R := thermal D β S γ
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ CauchySeq R ∧
      ∃ v : ℝ, Tendsto R atTop (𝓝 v) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let a := D.a₀ / 2 ^ n
        (∀ m ≥ n, |R n - R m| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ))) ∧
        |R n - v| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ)) :=
  parseval_P D γ L hL hgrid S heat W.estimates

end KS
