import KSRefinement.DoubleFirst

/-!
# The maximum over both time variables

For the outer maximum use the pair of an inner time and a spatial
site as the index set. No time discretization is needed.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Wilson
variable {N : ℕ} [NeZero N]
variable {F : Ω → Field N} {l : List (Vertex N)} {u α p s : ℝ} {d : ℕ}
variable {U V v w : ℝ} {i j : Bool}
variable {Y : Bool → ℝ → Ω → SpatialHeat.Field N}

def doubleMax (Y : Bool → ℝ → Ω → SpatialHeat.Field N) :=
  maxTime N (2/5) (firstMax Y false)

def inside (Y : Bool → ℝ → Ω → SpatialHeat.Field N) (j : Bool) (v : ℝ) (x : Ω)
    (z : unitInterval × Vertex N) :=
  length N z.1 ^ (83/50:ℝ) * outer N j v (Y false z.1 x) z.2

variable [TopologicalSpace Ω]

theorem DoubleData.first_attains (h : DoubleData μ k Y b) (j : Bool) (v : ℝ) (x : Ω) :
    Attains (inside Y j v x) (firstMax Y j v x) := by
  exact maxTime_attains (F := fun t x => outer N j v (Y false t x))
    (A := fun t => height Y false j t v) N (p := 83/50) (by norm_num) x
    ((h.height_cont false j v).comp (continuous_id.prodMk (continuous_const (y := x))))
    (fun _ _ => Attains.pi _)

theorem DoubleData.double_cont (h : DoubleData μ k Y b) : Continuous (doubleMax Y) :=
  maxTime_continuous N (by norm_num) (h.first_cont false)

omit [MeasurableSpace Ω] [TopologicalSpace Ω] in
theorem inside_cont (Y : Bool → ℝ → Ω → SpatialHeat.Field N) (j : Bool) (x : Ω)
    (z : unitInterval × Vertex N) : Continuous (fun v => inside Y j v x z) :=
  continuous_const.mul ((continuous_apply _).comp
    ((outer_cont N j).clm_apply continuous_const))

omit [MeasurableSpace Ω] [TopologicalSpace Ω] in
theorem inside_deriv (Y : Bool → ℝ → Ω → SpatialHeat.Field N) (v : ℝ) (x : Ω)
    (z : unitInterval × Vertex N) :
    HasDerivAt (fun t => inside Y false t x z) (inside Y true v x z) v :=
  (hasDerivAt_pi.mp (outer_deriv v (Y false z.1 x)) z.2).const_mul _

omit [MeasurableSpace Ω] in
theorem maxTime_ge {A : ℝ → Ω → ℝ}
    (N : ℕ) [NeZero N] (hp : 0 ≤ p) (hc : Continuous (fun z : ℝ × Ω => A z.1 z.2))
    (hu : u ∈ Icc (0:ℝ) 1) (x : Ω) :
    length N u ^ p * A u x ≤ maxTime N p A x := by
  have ht : Continuous (fun t => A t x) :=
    hc.comp (continuous_id.prodMk (continuous_const (y := x)))
  exact (le_abs_self _).trans
    ((peak_attain ((weight_continuous N hp).mul ht)).le ⟨u,hu⟩)

theorem DoubleData.dominates (h : DoubleData μ k Y b)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (x : Ω) :
    length N v ^ (2/5:ℝ) * (length N u ^ (83/50:ℝ) * ‖heat N v (Y false u x)‖) ≤
      doubleMax Y x := by
  have ha := maxTime_ge (A := fun t => height Y false false t v)
    N (p := 83/50) (by norm_num) (h.height_cont false false v) hu x
  have hb := maxTime_ge (A := firstMax Y false) N (p := 2/5) (by norm_num)
    (h.first_cont false) hv x
  exact (mul_le_mul_of_nonneg_left ha
    (Real.rpow_nonneg (length_pos N hv.1).le _)).trans hb

variable [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [SFinite μ]

theorem DoubleData.maximum (h : DoubleData μ (2*m) Y b) (hm : 300 ≤ m) :
    MeanBound μ (fun x => doubleMax Y x ^ (2*m)) ((32768*b)^(2*m)) := by
  have h₀ (v) (hv : v ∈ Icc (0:ℝ) 1) := h.first hm false hv
  have h₁ (v) (hv : v ∈ Icc (0:ℝ) 1) := h.first hm true hv
  simp only [jump,ite_false,Bool.false_eq_true,ite_true,mul_one] at h₀ h₁
  have hh := time_bound (F := inside Y false) (G := inside Y true)
    (A := firstMax Y false) (D := firstMax Y true)
    (p := 2/5) (by omega) (by norm_num) (by norm_num)
    (h.first_cont false) (h.first_cont true) (inside_cont Y false) (inside_cont Y true)
    (fun v _ => inside_deriv Y v) (fun v _ => h.first_attains false v)
    (fun v _ => h.first_attains true v) h₀ h₁
  refine hh.mono ?_
  refine (mul_le_mul (timeCost_le (by omega)) (combined_cost (by omega) h.cost)
    (by unfold spaceCost; have := h.cost; have := timeCost_pos (2*m); positivity)
    (by positivity)).trans ?_
  rw [← mul_pow,← mul_assoc,show (8:ℝ)*4096=32768 by norm_num]

end KS.Maximal
