import KSRefinement.TrackShort

/-!
# Exact free paths in the half-angle metric
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open NormedSpace

def geodesic (g : SU2) (x : Color) (t : ℝ) : Quat :=
  NormedSpace.exp ℝ (t • Cube.embed x) * g

def tangent (g : SU2) (x : Color) (t : ℝ) : Quat :=
  NormedSpace.exp ℝ (t • Cube.embed x) * Cube.embed x * g

theorem geodesic_eq (g : SU2) (x : Color) (t : ℝ) :
    geodesic g x t = ((Cube.rotate (t • x) * g : SU2) : Quat) := by
  rw [geodesic,Submonoid.coe_mul,rotate_val,map_smul]

theorem tangent_norm (g : SU2) (x : Color) (t : ℝ) : ‖tangent g x t‖ = ‖Cube.embed x‖ := by
  have ht : ‖NormedSpace.exp ℝ (t • Cube.embed x)‖ = 1 :=
    Axial.unit_norm (Binary.linkExp t (Cube.embed x) (embed_skew x))
  rw [tangent,norm_mul,norm_mul,ht,Axial.unit_norm,mul_one,one_mul]

theorem geodesic_d (g : SU2) (x : Color) (t : ℝ) :
    HasDerivAt (geodesic g x) (tangent g x t) t :=
  (hasDerivAt_exp_smul_const (Cube.embed x) t).mul_const _

theorem embed_sq (x : Color) :
    Cube.embed x * Cube.embed x = (-‖Cube.embed x‖^2:ℝ) • (1:Quat) := by
  have he := Quaternion.self_mul_star (Cube.embed x)
  rw [embed_skew,mul_neg,neg_eq_iff_eq_neg,Quaternion.normSq_eq_norm_mul_self] at he
  rw [he,neg_smul,← Quaternion.coe_mul_eq_smul,mul_one,sq]

theorem tangent_d (g : SU2) (x : Color) (t : ℝ) :
    HasDerivAt (tangent g x) (-‖tangent g x t‖^2 • geodesic g x t) t := by
  have hd := ((hasDerivAt_exp_smul_const (Cube.embed x) t).mul_const (Cube.embed x)).mul_const
    (g : Quat)
  rw [mul_assoc (NormedSpace.exp ..),embed_sq,mul_smul_comm,mul_one,smul_mul_assoc] at hd
  rw [tangent_norm]
  exact hd

def line (g : SU2) (x : Color) : Track Quat :=
  ⟨fun t => geodesic g x t,
    (continuous_iff_continuousAt.mpr fun t => (geodesic_d g x t).continuousAt).comp
      continuous_subtype_val⟩

def arrow (g : SU2) (x : Color) : Track Quat :=
  ⟨fun t => tangent g x t,
    (continuous_iff_continuousAt.mpr fun t => (tangent_d g x t).continuousAt).comp
      continuous_subtype_val⟩

theorem line_slope (g : SU2) (x : Color) : Slope (line g x) (arrow g x) := by
  intro t ht
  rw [show extend (arrow g x) t = tangent g x t by
    rw [extend,projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]; rfl]
  apply (geodesic_d g x t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  rw [extend,projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)]
  rfl

theorem arrow_slope (g : SU2) (x : Color) {k : Track Quat}
    (hk : ∀ t, k t = -‖arrow g x t‖^2 • line g x t) : Slope (arrow g x) k := by
  intro t ht
  rw [show extend k t = k (projIcc 0 1 zero_le_one t) by rfl,projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht),hk]
  apply (tangent_d g x t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  rw [extend,projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)]
  rfl

end KS.Microscopic.Path
