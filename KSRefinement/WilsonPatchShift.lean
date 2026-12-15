import KSRefinement.HeatComparisonGradient
import KSRefinement.WilsonSecond

/-!
# Displacing the Wilson stencil to the common sampled point
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Finset Smooth Set
variable {M m : ℕ} [NeZero M] {f : Data N} {a : Vertex N} {b : Vertex M} {A B E K t τ : ℝ}

def Nearby (a : Vertex N) : Prop := ∃ i j : Arm, a = dir N i - dir N j

omit [NeZero N] in
theorem nearby_zero (N : ℕ) : Nearby (0 : Vertex N) :=
  ⟨none,none,by simp [dir]⟩

omit [NeZero N] in
theorem nearby_dir (N : ℕ) (i : Arm) : Nearby (dir N i) :=
  ⟨i,none,by simp [dir]⟩

omit [NeZero N] in
theorem nearby_offset (N : ℕ) (s : Slot) : Nearby (offset N s) :=
  ⟨_,_,rfl⟩

omit [NeZero N] in
theorem nearby_base (N : ℕ) (s : Slot) (b : Bool) : Nearby (base N s b) := by
  unfold base
  split
  · exact nearby_zero N
  exact nearby_dir _ _

theorem Nearby.bound (h : Nearby a) (hf : Slope f B) (c : Component) (x : Vertex N) :
    ‖f c (x+a) - f c x‖ ≤ 2 * mesh N * B := by
  have hp := mul_nonneg (mesh_pos N).le hf.nonneg
  obtain ⟨i,j,rfl⟩ := h
  rw [← add_sub_assoc,sub_eq_add_neg (x+dir N i), mul_assoc,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f c (x+dir N i)) _).trans (add_le_add ?_ ?_)
  · cases j with
    | none => simpa only [dir,neg_zero,add_zero,sub_self,norm_zero] using hp
    | some j => exact hf.change (step_neg j) _ _
  cases i with
  | none => simpa only [dir,add_zero,sub_self,norm_zero] using hp
  | some i => exact hf.change (step_axis i) _ _

omit [NeZero N] [NeZero M] in
theorem sample_apply_raw (M m : ℕ) [NeZero M] [NeZero N] (f : Data N)
    (c : Component) (x : Vertex M) : sample M N m f c x = f c (aligned N m x) := rfl

theorem Nearby.sample_shift (hn : N = M*m) (ha : Nearby a) (hb : Nearby b)
    (hf : Slope f B) (c : Component) (x : Vertex M) :
    ‖sample M N m f c (x+b) - f c (aligned N m x+a)‖ ≤ 4*mesh M*B := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sample M N m f c x) _).trans ?_
  rw [norm_sub_rev (sample M N m f c x)]
  have hh := ha.bound hf c (aligned N m x)
  have he := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mesh_order hn) zero_le_two) hf.nonneg)
  exact (add_le_add (hb.bound (hf.sample_bound hn) c x) he).trans_eq (by ring)

theorem Nearby.sample_diff (hn : N = M*m) (ha : Nearby a) (hb : Nearby b)
    {v : Vertex N} {w : Vertex M} (hv : step v) (hw : aligned N m w = m • v)
    (hf : Second f E) (c : Component) (x : Vertex M) :
    ‖D w (sample M N m f) c (x+b) - D v f c (aligned N m x+a)‖ ≤ 5*mesh M*E := by
  rw [D_sample hn hw]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sample M N m (D v f) c (x+b)) _).trans ?_
  have he := (at_le (sample M N m (longD M m v f - D v f)) c (x+b)).trans
    ((sample_bound ..).trans (longD_error hn hv (hf v hv)))
  rw [map_sub,Pi.sub_apply,Pi.sub_apply] at he
  exact (add_le_add he (ha.sample_shift hn hb (hf v hv) c x)).trans_eq (by ring)

theorem patch_center (hf : Slope f B) (x : Vertex N) :
    ‖patch x f - flat (center f x)‖ ≤ 2 * mesh N * B := by
  have := hf.nonneg
  have := mesh_pos N
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s =>
    (nearby_offset N s).bound hf (channel s) x

theorem patch_sample (hn : N = M*m) (hf : Slope f B) (x : Vertex M) :
    ‖patch x (sample M N m f) - patch (aligned N m x) f‖ ≤ 4 * mesh M * B := by
  have := hf.nonneg
  have := mesh_pos M
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s =>
    (nearby_offset N s).sample_shift hn (nearby_offset M s) hf (channel s) x

end KS.SpatialFlow.Local
