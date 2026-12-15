import KSRefinement.WilsonGaugeRate

/-!
# Uniform bounds for the exponential and ambient log coordinates
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Smooth Finset
variable {J K A B C E : ℝ} {f g X : Data N} {U : Config N}
  {x : Vertex N} {i : Fin 2} {a b t : ℝ} {s : Set ℝ}

def expLink (v : Color) : Quat := rotate v

structure Geometry (J : ℝ) : Prop where
  one : 1 ≤ J
  exp : ∀ v : Color, ‖v‖ < 2 → AtBound 1 expLink v J
  log : ∀ c : Fin 3, ∀ q : Quat, ‖q‖ < 2 → AtBound 2 (Axial.component c) q J

theorem geometry_threshold : ∃ C : ℝ, 1 ≤ C ∧ ∀ J, C ≤ J → Geometry J := by
  have he : ContDiff ℝ 1 expLink := contDiff_iff_contDiffAt.mpr (Flat.rotate_smooth 1)
  obtain ⟨B,hB,hb⟩ := compact_bounds (n := 1) (isCompact_closedBall (0 : Color) 2) he
  choose R hR hr using fun c => compact_bounds (isCompact_closedBall (0 : Quat) 2)
    (Axial.component_smooth c 2)
  let C := B + ∑ c, R c
  have hh : B ≤ C := le_add_of_nonneg_right (sum_nonneg fun c _ => zero_le_one.trans (hR c))
  refine ⟨C,hB.trans hh,fun J hJ => ⟨hB.trans (hh.trans hJ),?_,?_⟩⟩
  · intro v hv
    exact ⟨zero_le_one.trans (hB.trans (hh.trans hJ)),he.contDiffAt,fun i hi =>
      (hb i hi v (mem_closedBall_zero_iff.mpr hv.le)).trans (hh.trans hJ)⟩
  intro c q hq
  have hc : R c ≤ C := (single_le_sum (f := R) (fun i _ => zero_le_one.trans (hR i))
    (mem_univ c)).trans (le_add_of_nonneg_left (zero_le_one.trans hB))
  exact ⟨zero_le_one.trans (hB.trans (hh.trans hJ)),(Axial.component_smooth c 2).contDiffAt,
    fun i hi => (hr c i hi q (mem_closedBall_zero_iff.mpr hq.le)).trans (hc.trans hJ)⟩

theorem Geometry.pos (h : Geometry J) : 0 < J := zero_lt_one.trans_le h.one

theorem Geometry.dlog (h : Geometry J) (c : Fin 3) (p : SU2) :
    ‖fderiv ℝ (Axial.component c) (p : Quat)‖ ≤ J :=
  ((h.log c p (by rw [Block.norm_unit]; norm_num)).fderiv_le).value

theorem Geometry.dlog_diff (h : Geometry J) (c : Fin 3) (p q : SU2) :
    ‖fderiv ℝ (Axial.component c) (p : Quat) - fderiv ℝ (Axial.component c) (q : Quat)‖ ≤
      J * ‖(p : Quat) - q‖ :=
  ball_lipschitz (fun v hv => (h.log c v hv).fderiv_le)
    (by rw [Block.norm_unit]; norm_num) (by rw [Block.norm_unit]; norm_num)

theorem Geometry.log_diff (h : Geometry J) (c : Fin 3) (p q : SU2) :
    ‖Axial.component c p - Axial.component c q‖ ≤ J * ‖(p : Quat) - q‖ :=
  ball_lipschitz (fun v hv => (h.log c v hv).lower (show 1 ≤ 2 by decide))
    (by rw [Block.norm_unit]; norm_num) (by rw [Block.norm_unit]; norm_num)

theorem Geometry.rotate_diff (h : Geometry J) {v w : Color} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖(rotate v : Quat) - rotate w‖ ≤ J * ‖v-w‖ :=
  ball_lipschitz h.exp (hw.trans_lt one_lt_two) (hv.trans_lt one_lt_two)

theorem Geometry.links_diff (h : Geometry J) (hf : mesh N * ‖f‖ ≤ 1)
    (hg : mesh N * ‖g‖ ≤ 1) (x : Vertex N) (i : Fin 2) :
    ‖(links f x i : Quat) - links g x i‖ ≤ J * (mesh N * ‖f-g‖) := by
  refine (h.rotate_diff ((link_size f x i).trans hf) ((link_size g x i).trans hg)).trans
    (mul_le_mul_of_nonneg_left ?_ h.pos.le)
  have he := link_size (f-g) x i
  simp only [Pi.sub_apply,mul_sub] at he
  exact he

theorem Geometry.link_slope (h : Geometry J) (hf : mesh N * ‖f‖ ≤ 1)
    (hb : Slope f B) : LinkSlope (links f) (J*B) := by
  intro x i j
  have hh := (mul_le_mul_of_nonneg_left (shift_norm (axis j) f) (mesh_pos N).le).trans hf
  refine (h.links_diff hh hf x i).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb.shift_sub (step_axis j)) (mesh_pos N).le)
      h.pos.le).trans_eq (by ring)

end KS.SpatialFlow.Local
