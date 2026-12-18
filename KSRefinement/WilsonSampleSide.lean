import KSRefinement.WilsonBlockSlope
import KSRefinement.WilsonLinkChart

/-!
# Comparison of exact transport and sampling at the restart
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
variable {M m : ℕ} [NeZero M] {z : Vertex M} {y : Data M}
open FlowTransfer

theorem rotate_nsmul (m : ℕ) (v : Color) : Cube.rotate (m • v) = Cube.rotate v ^ m := by
  apply Subtype.ext
  change (Cube.rotate (m • v) : Quat) = (Cube.rotate v : Quat)^m
  let _ : NormedAlgebra ℚ Quat := .restrictScalars ℚ ℝ _
  rw [rotate_val,rotate_val,map_nsmul,NormedSpace.exp_nsmul]

theorem sample_power (hn : N = M*m) (f : Data N) (z : Vertex M) (i : Fin 2) :
    links (sample M N m f) z i = (links f (aligned N m z) i)^m := by
  unfold links
  rw [← rotate_nsmul]
  congr 1
  funext c
  rw [Pi.smul_apply,← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul,← mul_assoc,mesh_factor hn]
  rfl

omit [NeZero N] in
theorem side_power (h : LinkSlope U B) (hb : 0 ≤ B) (x : Vertex N) (i : Fin 2) (n : ℕ) :
    ‖(side U x i n : Quat) - (↑(U x i ^ n) : Quat)‖ ≤ (n:ℝ)^2*(mesh N^2*B) := by
  have hp : 0 ≤ mesh N^2*B := mul_nonneg (sq_nonneg _) hb
  induction n with
  | zero => simp [side_zero]
  | succ n ih =>
    rw [side_succ,pow_succ,Nat.cast_succ]
    have hh := along_axis i (fun z => (U z i : Quat)) (fun z => h z i i) x n
    refine (chord_mul ..).trans ((add_le_add ih hh).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [Nat.cast_nonneg (α := ℝ) n]) hp

theorem Geometry.sample_chord (h : Geometry J) (hn : N = M*m)
    (hf : mesh N * ‖f‖ ≤ 1) (hb : Slope f B) (z : Vertex M) (i : Fin 2) :
    ‖(block M m (links f) z i : Quat) - links (sample M N m f) z i‖ ≤
      mesh M^2 * (J*B) := by
  rw [sample_power hn,← mesh_factor hn,mul_pow,mul_assoc]
  exact side_power (h.link_slope hf hb) (mul_nonneg h.pos.le hb.nonneg) _ _ _


theorem Geometry.sample_coord (h : Geometry J) (hn : N = M*m)
    (hf : mesh N * ‖f‖ ≤ 1) (hb : Slope f B) (hr : Radius C)
    (hm : mesh M * ‖f‖ ≤ C) :
    ‖coord (block M m (links f)) - sample M N m f‖ ≤ J * (mesh M * (J*B)) := by
  have he := hr.coord_links ((mul_le_mul_of_nonneg_left (sample_bound M m f)
    (mesh_pos M).le).trans hm)
  have hh := h.coord_diff (U := block M m (links f)) (V := links (sample M N m f))
    (E := mesh M * (J*B)) (fun z i => (h.sample_chord hn hf hb z i).trans_eq (by ring))
  rwa [he] at hh

theorem Geometry.start_gap (h : Geometry J) (hn : N = M*m)
    (hf : mesh N * ‖f‖ ≤ 1) (hb : Slope f B) (hr : Radius C)
    (hm : mesh M * ‖f‖ ≤ C) (hy : mesh M * ‖y‖ ≤ C)
    (he : ‖y - sample M N m f‖ ≤ E) :
    ‖coord (links y) - coord (block M m (links f))‖ ≤ E + J * (mesh M * (J*B)) := by
  rw [hr.coord_links hy]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sample M N m f) _).trans (add_le_add he ?_)
  rw [norm_sub_rev]
  exact h.sample_coord hn hf hb hr hm

end KS.SpatialFlow.Local
