import KSRefinement.WilsonLinkChart
import KSRefinement.WilsonShortTime

/-!
# The frozen reference divergence costs no further difference

In the relative equation the same reference velocity acts on both
links. Its two endpoint factors are bounded by first differences of
the reference. Differentiating the log chart introduces no mesh loss.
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

def endpoints (p v w : Quat) := v*p - p*w

theorem endpoints_le (p : SU2) {v w : Quat} (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖endpoints p v w‖ ≤ 2*B := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,Block.norm_unit,mul_one,one_mul,two_mul]
  exact add_le_add hv hw

theorem endpoints_diff (p q : SU2) {v w : Quat} (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖endpoints p v w - endpoints q v w‖ ≤ 2*B*‖(p:Quat)-q‖ := by
  rw [endpoints,endpoints,sub_sub_sub_comm,← mul_sub,← sub_mul]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,mul_comm _ ‖w‖,← add_mul,two_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add hv hw) (norm_nonneg _)

theorem Geometry.gauge_diff (h : Geometry J) (c : Fin 3) (p q : SU2)
    {v w : Quat} (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖fderiv ℝ (Axial.component c) (p : Quat) (endpoints p v w) -
      fderiv ℝ (Axial.component c) (q : Quat) (endpoints q v w)‖ ≤
        4*J*B*‖(p:Quat)-q‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (fderiv ℝ (Axial.component c) (p : Quat) (endpoints q v w)) _).trans ?_
  rw [← map_sub,← ContinuousLinearMap.sub_apply]
  have he := ((fderiv ℝ (Axial.component c) (p : Quat)).le_opNorm _).trans
    (mul_le_mul (h.dlog c p) (endpoints_diff p q hv hw) (norm_nonneg _) h.pos.le)
  have hd := ((fderiv ℝ (Axial.component c) (p : Quat) -
    fderiv ℝ (Axial.component c) (q : Quat)).le_opNorm _).trans
      (mul_le_mul (h.dlog_diff c p q) (endpoints_le q hv hw)
        (norm_nonneg _) (mul_nonneg h.pos.le (norm_nonneg _)))
  exact (add_le_add he hd).trans_eq (by ring)

theorem Geometry.gaugeRate_diff (h : Geometry J)
    (hf : mesh N * ‖f‖ ≤ 1) (hg : mesh N * ‖g‖ ≤ 1) (hx : Slope X B) :
    ‖gaugeRate f X - gaugeRate g X‖ ≤ 24*J^2*B*‖f-g‖ := by
  have hb := hx.nonneg
  have hj := h.pos
  refine data_le (by positivity) fun o x => ?_
  rw [Pi.sub_apply,Pi.sub_apply,gaugeRate,gaugeRate,← mul_sub,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg N)]
  have he := h.gauge_diff o.2 (links f x o.1) (links g x o.1)
    (divergence_le hx x) (divergence_le hx (x+axis o.1))
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (h.links_diff hf hg x o.1) (by positivity))) (Nat.cast_nonneg N)).trans_eq ?_
  have hh : (N:ℝ) * mesh N = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  linear_combination 24 * J^2 * B * ‖f-g‖ * hh

def relativeSource (f X : Data N) := nonlinear f - nonlinear X - (gaugeRate f X - gaugeRate X X)

theorem relative_sub (f X : Data N) :
    relative f X - relative X X = Δ N (f-X) + relativeSource f X := by
  rw [relative,relative,rate_split,rate_split,relativeSource,map_sub]
  abel

theorem Geometry.relative_bound (h : Geometry J) (k : Scale K)
    (hf : ‖f‖ ≤ A) (hx : ‖X‖ ≤ A) (ha : mesh N * A ≤ 1) (hb : Slope X B) (hd : Slope (f-X) E) :
    ‖relativeSource f X‖ ≤ mass * (A * E + ‖f-X‖ * B) + K * A^2 * ‖f-X‖ +
      24*J^2*B*‖f-X‖ := by
  have hm := (mesh_pos N).le
  exact (norm_sub_le ..).trans (add_le_add
    (k.smooth.nonlinear_diff hf hx ha hb hd)
    (h.gaugeRate_diff ((mul_le_mul_of_nonneg_left hf hm).trans ha)
      ((mul_le_mul_of_nonneg_left hx hm).trans ha) hb))

end KS.SpatialFlow.Local
