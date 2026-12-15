import KSRefinement.GaugeSelection
import KSRefinement.PhysicalReplay

/-!
# Initial small links at the terminal cutoff

The cost threshold is of order S^(49/50). Passing to chordal
curvature takes a square root, and the global gauge takes one more.
Here z is the log of the number of spatial sites per direction.
-/
noncomputable section
namespace KS.Reconstruction
open Wilson Cover Axial KS.Grid MeasureTheory Real Filter Topology
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n i j k : ℕ} [NeZero N] [NeZero T] {c b C B A d δ r z : ℝ}

open Trial

def initialScale (z : ℝ) := exp (-(49/200:ℝ)*z)

theorem initialScale_pos (z : ℝ) : 0 < initialScale z := exp_pos _

theorem initialScale_limit : Tendsto initialScale atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(49/200:ℝ) < 0))

theorem initialScale_power (hz : 0 ≤ z) :
    exp z * initialScale z ≤ exp (4/5*z) := by
  rw [initialScale,← exp_add,exp_le_exp]
  linarith

theorem fourth_root (hc : 0 < c) (i : ℕ) :
    √(√(2*Tile.width N i c)) = √(√(2*c))*initialScale (level N i) := by
  rw [Tile.width,← mesh,Tile.cutoff_eq _ (exp_pos _),← exp_mul,← mul_assoc,
    sqrt_mul (by positivity),sqrt_mul (by positivity),← exp_half,← exp_half,initialScale]
  congr 2
  ring

theorem period_term (N T : ℕ) [NeZero N] [NeZero T] (i : ℕ) :
    1/((min (N*2^i) (T*2^i):ℕ):ℝ) ≤ N*initialScale (level N i) := by
  have hn := NeZero.pos N
  have ht := NeZero.pos T
  have hm : 2^i ≤ min (N*2^i) (T*2^i) :=
    le_min (Nat.le_mul_of_pos_left _ hn) (Nat.le_mul_of_pos_left _ ht)
  have he : exp (-level N i) ≤ initialScale (level N i) :=
    exp_le_exp.mpr (by linarith [Trial.nonneg N i])
  apply le_trans _ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [exp_neg,mesh,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)

theorem initial_choice (N : ℕ) [NeZero N] (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℕ, ∀ [NeZero T], ∀ i : ℕ,
      ∃ G : States N T i → Frames (N*2^i) (T*2^i), Measurable G ∧
        ∀ U ∈ support (N*2^i) (T*2^i) (Tile.width N i c), ∀ e,
          gap (lift (spacetimeGauge (G U) U) e) < A*initialScale (level N i) := by
  obtain ⟨C,hc',hg⟩ := KS.Gauge.small_gauge
  let A := C*(√(√(2*c))+N)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A+1,by positivity,fun T _ i => choose_frame (support_measurable _ _ _) ?_⟩
  intro U hu
  have hn := NeZero.pos N
  have ht := NeZero.pos T
  have hw : 0 < Tile.width N i c := Tile.cutoff_pos hc (by positivity)
  have hr : Axial.Regular (√(2*Tile.width N i c)) (lift U) := by
    intro x j l
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [gap_sq,sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (hu x j l).le zero_le_two
  obtain ⟨g,hg,h⟩ := hg _ _ (by positivity) (by positivity) _ (sqrt_nonneg _) _ (repeats U) hr
  refine ⟨g,hg,fun e => (h e).trans_lt ?_⟩
  rw [fourth_root hc i]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (show A < A+1 by linarith)
    (initialScale_pos (level N i)))
  rw [show A = C*(√(√(2*c))+N) from rfl,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (period_term N T i)) hc'.le

end KS.Reconstruction
