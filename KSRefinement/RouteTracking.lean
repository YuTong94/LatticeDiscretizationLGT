import KSRefinement.RouteInputs

/-!
# A deterministic condition for transferring a normal event

No measurability of the relation, frame choice or admissible joint
paths is required. It suffices to advance the relation on all inputs
that can still lead to a successful unrestricted normal history.
-/
noncomputable section
namespace KS.Tile.Route
open MeasureTheory ProbabilityTheory Block Trial Flat Transport Set Reconstruction Axial KS.Grid Cube Wilson
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n j : ℕ} [NeZero N] [NeZero T] {S : Schedule} {A : Interaction S}
    {hA : A.Regular} {R : Route N T n S.k} {ξ : Measure (States N T n)} [IsFiniteMeasure ξ]
    {c ρ B : ℝ} {H : RecoveryBounds N A hA ρ c}
    {E : Set R.Inputs} {D : Set (States N T n)}

abbrev PathRelation {k : ℕ} (R : Route N T n k) :=
  (j : ℕ) → States N T (R.L j).i → R.Inputs → Prop

def Advance (R : Route N T n S.k) (H : RecoveryBounds N A hA ρ c)
    (E : Set R.Inputs) (P : R.PathRelation) (j : ℕ) (hj : j < R.J)
    (U : States N T (R.L (j+1)).i) (x : R.Inputs) : Prop :=
  let i := (R.L j).i
  let l := (R.L (j+1)).i
  let Q := charts A hA (i-l)
  let t := R.variance ρ j
  ∃ g : Frame, Period (N*2^l) (T*2^l) g ∧ ∃ W : States N T l,
    lift W = Axial.gauge g (lift U) ∧
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ H.d₀ ∧ (∀ e, gap (lift W e) ≤ d) ∧
    (Q.near W → ∀ z : R.Axes j → ℝ,
      let x' := Function.update x ⟨j,hj⟩ z
      viable E j x' → ∀ w : R.Axes j → ℝ,
      ‖w - √t • z‖ ≤ H.L * (d + t^(49/100:ℝ)) * t →
      (z ∈ Shell.box _ (Shell.cutoff H.z t) → w ∈ Shell.box _ (Shell.radius H.z t)) →
      ∀ V : States N T i, R.stepMap j V = U →
        ShellChart.carried _ _ (i-l) g (readFine N T (R.stride _ hj).1.le V) =
          Q.restoration (n-i) W w →
        P j V x')

structure Tracking (R : Route N T n S.k) (H : RecoveryBounds N A hA ρ c)
    (E : Set R.Inputs) (D : Set (States N T n)) where
  path : R.PathRelation
  next : ∀ j, ∀ hj : j < R.J, ∀ U ∈ Trial.support _ _ (width N (R.L (j+1)).i c),
    ∀ x, path (j+1) U x → viable E (j+1) x → R.Advance H E path j hj U x
  finish : ∀ U x, path 0 U x → x ∉ E → R.home U ∉ D

def heights (R : Route N T n S.k) (_H : RecoveryBounds N A hA ρ c) :=
  R.cuts c (preliminaryWidth (charts A hA) c)

def errorScore (R : Route N T n S.k) (H : RecoveryBounds N A hA ρ c)
    (D : Set (States N T n)) (j : ℕ) :=
  R.chance (R.heights H) S.positive ρ A.atRatio D j

theorem error_score (R : Route N T n S.k) (H : RecoveryBounds N A hA ρ c) (hD : MeasurableSet D) (j : ℕ) :
    Score (R.errorScore H D j) :=
  R.chance_score _ _ _ _ hD j

end KS.Tile.Route
