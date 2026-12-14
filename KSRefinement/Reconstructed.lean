import KSRefinement.HistoryTail
import KSRefinement.FlowTransfer
import KSRefinement.Main
import KSRefinement.MixedHistory

/-!
# Coupled reconstruction and link comparison imply the two observable inputs

The additional randomness in the Gaussian construction is integrated out by
projection to the trial marginal. On its success set, link estimates at each
insertion time control the actual Wilson observable, including the dependence
on physical length. Mesh sizes here are expressed in units of the period.
-/

noncomputable section
namespace KS
open MeasureTheory Real

/-- A regular event with a family of tilings and conditional moment bounds.
The smallness of its complement and positivity of the normalizer are derived. -/
structure BoardLaw {X : Type} [MeasurableSpace X] (μ : Measure X) (P : Parameters)
    (z : ℝ) where
  event : Set X
  measurable : MeasurableSet event
  t : ℝ
  threshold : TailBound P t
  fine : t ≤ z
  boards : Chessboard.BoardHistory μ P.c P.A (exp z) eventᶜ

def BoardLaw.regular {X : Type} [MeasurableSpace X] {μ : Measure X} {P : Parameters}
    {z : ℝ} (B : BoardLaw μ P z) (prob : IsProbabilityMeasure μ) : Regular μ P z :=
  letI := prob
  Regular.ofFineBoard B.measurable B.threshold B.fine B.boards

variable {N T : ℕ} [NeZero N] [NeZero T]

theorem grid_spacing (N i : ℕ) [NeZero N] :
    (1 / (N:ℝ)) / 2^i = exp (-(level N i)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [level_eq N i (NeZero.pos _), exp_neg, exp_log (by positivity)]
  field_simp

theorem grid_level_nonneg (N i : ℕ) [NeZero N] : 0 ≤ level N i := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  rw [level_eq N i (NeZero.pos _)]
  exact log_nonneg (one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (by norm_num)))

/-- Data on one endpoint of a cutoff comparison. The level m is microscopic,
i indexes the common lattice, and j indexes the coarsest reconstruction level.
The Gaussian and stopping estimates belong to a joint probability space.
Neither a final success probability nor a bound on traced loops is a field. -/
structure Reconstructed (D : Lattice N T) (γ : List Wilson.Rectangle)
    (P : Parameters) (m i j : ℕ) (p : (D.family γ).Ω m → (D.family γ).Ω i) where
  regular : Regular ((D.family γ).μ m) P (level N j)
  trial : Measure ((D.family γ).Ω m)
  trial_prob : IsProbabilityMeasure trial
  backwards : Backward regular.law trial P.A (level N j)
  success : Set ((D.family γ).Ω m)
  measurable : MeasurableSet success
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  proj : Ω → (D.family γ).Ω m
  hproj : Measurable proj
  law : μ.map proj = trial
  J : ℕ
  V : ℝ
  coords : Reconstruction.Coordinates μ V (level N j) J
  stop : Reconstruction.Stopping μ J
  A : ℝ
  d : ℝ
  B : ℝ
  hd : 0 < d
  large : max (Reconstruction.threshold (18*V) (1/2) P.c)
    (Reconstruction.threshold A d P.c) ≤ level N j
  clip : ∀ k, stop.ε k ≤ Reconstruction.levelCost A d (coords.grid.r k)
  other : Set Ω
  hother : μ.real other ≤ B * rare P.c (level N j)
  absorb : B + 2 ≤ P.A
  works : ∀ ω ∉ other, (∀ k, ω ∈ stop.active k → ω ∉ stop.failure k) →
    (∀ k l, |coords.ξ k l ω| < (coords.grid.r k)^(-1/200:ℝ)) → proj ω ∈ success
  ordered : i ≤ m
  amp : ℝ
  amp_nonneg : 0 ≤ amp
  length_bound : log (4 + 6 * FlowTransfer.total γ * (1/(N:ℝ))) + amp ≤ P.A
  M : (D.family γ).Ω m → ℝ
  mismatch : (D.family γ).Ω m → ℝ
  lower : ∀ u ∈ success, 1 ≤ M u
  upper : ∀ u ∈ success, M u ≤ P.A * exp (10*level N j)
  nonneg : ∀ u ∈ success, 0 ≤ mismatch u
  transfer : ∀ u ∈ success, mismatch u ≤ M u * exp (-9*level N i/100)
  intervals : ∀ u ∈ success, ∀ r ∈ γ,
    let b := exp (-(level N i))
    let δ := exp (-(level N i)/10)
    b^2 ≤ δ → δ * (1 + M u)^(1000000:ℕ) ≤ P.c →
    Nonempty (FlowTransfer.Intervals (N := N) (m := m) (j := i)
      (D.flow m) (D.flow i) (slice u) (slice (p u)) r (1/(N:ℝ)) b
      (FlowTransfer.budget b δ (mismatch u)) (exp (amp * (1+M u)^(240000:ℕ))))

attribute [instance] Reconstructed.space

namespace Reconstructed

variable {D : Lattice N T} {γ : List Wilson.Rectangle} {P : Parameters}
  {m i j : ℕ} {p : (D.family γ).Ω m → (D.family γ).Ω i}

/-- Charge each kind of loss once on the coupling space. -/
theorem exceptional (R : Reconstructed D γ P m i j p) :
    R.trial.real R.successᶜ ≤ P.A * rare P.c (level N j) := by
  letI := R.prob
  have h := Reconstruction.success_rare_map R.proj R.hproj R.law R.coords R.stop
    R.hd R.large R.clip R.other R.success R.measurable R.hother R.works
  exact h.trans (mul_le_mul_of_nonneg_right R.absorb (exp_pos _).le)

/-- The deterministic input for the same map p used to compare coarse laws. -/
theorem compare (R : Reconstructed D γ P m i j p) (u : (D.family γ).Ω m)
    (hu : u ∈ R.success) :
    Good P.A P.c (level N i) (level N j)
      |(D.family γ).F m u - (D.family γ).F i (p u)| := by
  exact FlowTransfer.good (N := N) (m := m) (j := i) (γ := γ)
    (Φ := D.flow m) (Ψ := D.flow i) (U := slice u) (V := slice (p u))
    (by positivity) R.ordered (grid_spacing N i) (grid_level_nonneg N i)
    R.amp_nonneg R.length_bound (R.lower u hu) (R.upper u hu)
    (R.nonneg u hu) (R.transfer u hu) (R.intervals u hu)

/-- Both final observable estimates are consequences of the more local data. -/
def observable (R : Reconstructed D γ P m i j p) :
    ObservableData P (level N i) (level N j) ((D.family γ).μ m)
      ((D.family γ).F m) ((D.family γ).F i ∘ p) where
  regular := R.regular
  trial := R.trial
  trial_prob := R.trial_prob
  backwards := R.backwards
  success := R.success
  measurable := R.measurable
  small := R.exceptional
  compare := R.compare

end Reconstructed
end KS
