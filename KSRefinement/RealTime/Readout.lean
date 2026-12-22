import KSRefinement.RealTime.TimePair
import KSRefinement.RealTime.Translation

/-!
# Reading a shifted loop through a reconstruction history
-/
noncomputable section
namespace KS.RealTime
open Tile Trial Wilson MeasureTheory
variable {N : ℕ} [NeZero N] (M : Model N) (T : ℕ) [NeZero T]
  (γ : List Rectangle) (n i s : ℕ)

def observed (U : States N T n) := M.insertion γ n (U.1 s)

/-- The second field is always read at coarse time zero. -/
def offsetError (U : States N T n) :=
  |observed M T γ n s U - M.value T γ i (Binary.endpoint N T n i U)|

omit [NeZero T] in
theorem observed_measurable : Measurable (observed M T γ n s) :=
  (M.loop γ n).measurable.comp ((measurable_pi_apply _).comp measurable_fst)

omit [NeZero T] in
theorem observed_unit (U : States N T n) : |observed M T γ n s U| ≤ 1 :=
  (M.loop γ n).unit _

theorem offset_measurable : Measurable (offsetError M T γ n i s) :=
  continuous_abs.measurable.comp ((observed_measurable M T γ n s).sub
    ((((M.lattice T).family γ).measurable i).comp (Binary.measurable_endpoint N T n i)))

theorem offset_le (U : States N T n) : offsetError M T γ n i s U ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (observed_unit M T γ n s U)
    (((M.lattice T).family γ).unit i _)).trans (by norm_num))

theorem offset_integrable : Integrable (offsetError M T γ n i s) ((M.lattice T).laws n).μ := by
  let := ((M.lattice T).laws n).prob
  let L := (M.lattice T).family γ
  exact ((Comparison.integrable_unit _ (observed_measurable M T γ n s)
    (observed_unit M T γ n s)).sub (Comparison.integrable_unit _
      ((L.measurable i).comp (Binary.measurable_endpoint N T n i)) (fun _ => L.unit i _))).abs

theorem observed_same {n i : ℕ} (h : i = n) (U : States N T i) :
    observed M T γ n s (Binary.endpoint N T i n U) = observed M T γ i s U := by
  subst i
  rw [Binary.endpoint_refl]

end KS.RealTime

namespace KS.Tile.Route
open KS.Grid Trial Cover Reconstruction ShellChart Box Transport RealTime
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {w : R.Fields}

def timeSample (R : Route N T n k) (M : Model N) (γ : List Wilson.Rectangle)
    (j s : ℕ) (w : R.Fields) :=
  M.insertion γ (R.L j).i (SpatialFlow.links (R.timeData j s w))

theorem timeSample_eq (M : Model N) (γ : List Wilson.Rectangle) (s : ℕ)
    {V : States N T (R.L j).i} (h : R.represents j V (w j)) :
    R.timeSample M γ j s w = observed M T γ (R.L j).i s V := by
  obtain ⟨⟨g,hg,he⟩,_⟩ := h
  let f := KS.Grid.restrict (N*2^(R.L j).i) (T*2^(R.L j).i) g
  have hf : fromAngles (R.spacing j • w j) = spacetimeGauge f V := by
    apply KS.Grid.lift_injective
    rw [he,lift_gauge,show KS.Grid.extend f = g from extend_restrict hg]
  change M.insertion γ _ ((fromAngles (R.spacing j • w j)).1 s) = _
  rw [hf]
  exact M.insertion_gauge γ _ (f s) (V.1 s)

theorem RepresentsSegment.offset_error {V : States N T (R.L 0).i}
    (a : R.RepresentsSegment 0 V w) (M : Model N) (γ : List Wilson.Rectangle) (s : ℕ)
    (hl : l ≤ R.J) (hi : (R.L l).i = i) :
    offsetError M T γ n i s (R.home V) = |R.timeSample M γ 0 s w - R.sample M γ l w| := by
  rw [offsetError,timeSample_eq M γ s (a.current (Nat.zero_le _)),a.readout M γ hl hi]
  exact congrArg (fun x => |x - M.value T γ i (Binary.endpoint N T n i (R.home V))|)
    (observed_same M T γ s R.start V)

end KS.Tile.Route
