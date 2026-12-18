import KSRefinement.GaugeInitial
import KSRefinement.PatchEquations

/-!
# Initial connection in physical units

Use the same colored edge coordinates as the coarse input of the hard
constraint. These are honest link logarithms on the whole retained set.
-/
noncomputable section
namespace KS.Reconstruction
open Wilson Cover Axial KS.Grid MeasureTheory Real Filter Topology
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n i j k : ℕ} [NeZero N] [NeZero T] {c b C B A d δ r z : ℝ}

open Trial Flat

structure Selection (N T : ℕ) where
  pick : SpaceTime N T → Frames N T
  measurable : Measurable pick

namespace Selection
variable (G : Selection N T) (U : SpaceTime N T)

def links := lift (spacetimeGauge (G.pick U) U)

def logs := coarseAngles N T (G.links U)

def connection := (N:ℝ) • G.logs U

omit [NeZero N] [NeZero T] in
theorem measurable_frame : Measurable (fun U => spacetimeGauge (G.pick U) U) := by
  have := G.measurable
  unfold spacetimeGauge Wilson.gauge
  fun_prop

theorem measurable_links : Measurable G.links := by
  let : BorelSpace (SpaceTime N T) := Trial.borel _ _
  exact continuous_lift.measurable.comp G.measurable_frame

theorem measurable_logs : Measurable G.logs :=
  measurable_pi_iff.mpr fun e => (measurable_pi_apply e.2).comp
    (Cube.continuous_angle.measurable.comp
      ((measurable_pi_apply (site e.1.1,e.1.2)).comp G.measurable_links))

theorem measurable_connection : Measurable G.connection :=
  measurable_const.fun_smul G.measurable_logs

def Valid (C : ℝ) (z : ℝ) : Prop :=
  (∀ e, gap (G.links U e) < Chart.width/4) ∧
  ‖G.logs U‖ ≤ C * initialScale z ∧ ‖G.connection U‖ ≤ C * exp (4/5*z)

theorem inverse (h : G.Valid U C z) (e : Edge) :
    Cube.rotate (fun a => G.logs U ((project N T e.1,e.2),a)) = G.links U e := by
  have hr : G.links U (site (project N T e.1),e.2) = G.links U e :=
    depends _ (project_site _) _
  simp only [logs,coarseAngles,hr]
  exact Cube.rotate_angle (h.1 _)

theorem rescale (h : G.Valid U C z) (hz : exp z = N) (e : Edge) :
    Cube.rotate (fun a => exp (-z) * G.connection U ((project N T e.1,e.2),a)) =
      G.links U e := by
  rw [← G.inverse U h e]
  have he : exp (-z) * (N:ℝ) = 1 := by rw [← hz,← exp_add,neg_add_cancel,exp_zero]
  simp only [connection,Pi.smul_apply,smul_eq_mul,← mul_assoc,he,one_mul]

end Selection

/-- One measurable choice for a whole terminal grid. Its constants do
not depend on the time count or on the preceding finer cutoff. -/
theorem initial_connection (N : ℕ) [NeZero N] (hc : 0 < c) :
    ∃ C D : ℝ, 0 < C ∧ ∀ T : ℕ, ∀ [NeZero T], ∀ i, D ≤ level N i →
      ∃ G : Selection (N*2^i) (T*2^i),
        ∀ U ∈ support (N*2^i) (T*2^i) (Tile.width N i c), G.Valid U C (level N i) := by
  obtain ⟨A,ha,h⟩ := initial_choice N hc
  have hl := initialScale_limit.const_mul A
  rw [mul_zero] at hl
  obtain ⟨D,hD⟩ := eventually_atTop.mp (hl.eventually
    (gt_mem_nhds (div_pos Chart.width_pos (show (0:ℝ) < 4 by norm_num))))
  let C := coordCost*A+1
  have h₀ := coordCost_nonneg
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,D,hC,fun T _ i hi => ?_⟩
  obtain ⟨g,hg,hg'⟩ := h T i
  let G : Selection (N*2^i) (T*2^i) := ⟨g,hg⟩
  refine ⟨G,fun U hu => ?_⟩
  have hs : ‖G.logs U‖ ≤ C*initialScale (level N i) := by
    have hb := coarseAngles_bound (fun e => (hg' U hu e).le) (N*2^i) (T*2^i)
    rw [← mul_assoc] at hb
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (show coordCost*A ≤ C by unfold C; linarith)
      (initialScale_pos _).le
  refine ⟨fun e => (hg' U hu e).trans (hD _ hi),hs,?_⟩
  rw [Selection.connection,norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (N*2^i:ℕ)),
    ← mesh]
  apply (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (initialScale_power (Trial.nonneg _ _)) hC.le

end KS.Reconstruction
