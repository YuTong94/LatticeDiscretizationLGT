import KSRefinement.WilsonRelativeEstimate
import KSRefinement.WilsonConsistency

/-!
# Passing the blocked Wilson defect to the relative logarithmic equation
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
variable {V W : ℝ → Config N} {R : ℝ → Data N}

theorem euler_wind (U : Config N) (x : Vertex N) (i : Fin 2) :
    mesh N • (wind U i x * (U x i : Quat)) =
      (N:ℝ)^2 • (velocity U i x * (U x i : Quat)) := by
  rw [wind_eq,Pi.smul_apply,Pi.smul_apply,smul_mul_assoc,smul_mul_assoc,smul_smul (mesh N),
    mesh,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_smul]

def reference (W : ℝ → Config N) (u : ℝ) : Data N := coord (W u)

theorem Geometry.reference_rate (h : Geometry J) (hw : CloseMotion W C s t) (hi : Inside (W t))
    (hc : 0 ≤ C) :
    ∃ e : Data N, HasDerivWithinAt (reference W)
        (relative (reference W t) (reference W t) - e) s t ∧
      ‖e‖ ≤ J * mesh N * C := by
  choose d hd he using hw
  let R := reference W t
  let F : Data N := fun o x => (N:ℝ) * fderiv ℝ (Axial.component o.2) (W t x o.1) (d x o.1)
  have hm := mesh_pos N
  have hk := h.pos
  refine ⟨relative R R - F,?_,data_le (by positivity) (fun o x => ?_)⟩
  · rw [sub_sub_cancel]
    exact hasDerivWithinAt_pi.mpr fun o => hasDerivWithinAt_pi.mpr fun x =>
      coord_deriv (Y := W) (hd x o.1) o.2
  rw [Pi.sub_apply,Pi.sub_apply,relative_self,show links R = W t from hi.inverse,← euler_wind]
  unfold F
  rw [← mul_sub,← map_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N)]
  refine (mul_le_mul_of_nonneg_left
    (((fderiv ℝ (Axial.component o.2) (W t x o.1)).le_opNorm _).trans
      (mul_le_mul (h.dlog _ _) ((norm_sub_rev ..).trans_le (he x o.1))
        (norm_nonneg _) hk.le)) (Nat.cast_nonneg N)).trans_eq ?_
  have hn : (N:ℝ)*mesh N = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  linear_combination J * mesh N * C * hn

theorem reference_continuous (hw : ∀ u ∈ s, CloseMotion W C s u) :
    ContinuousOn (reference W) s := by
  refine continuousOn_pi.mpr fun o => continuousOn_pi.mpr fun x => fun u hu => ?_
  obtain ⟨_,hd,_⟩ := hw u hu x o.1
  exact (coord_deriv (Y := W) hd o.2).continuousWithinAt

theorem Framed.gap_deriv (H : Framed V (reference W) a b)
    (h : Geometry J) (hv : Evolves V ((N:ℝ)^2) a) (ht : t ∈ Icc a b)
    (hw : CloseMotion W C (Icc a b) t) (hi : Inside (W t)) (hc : 0 ≤ C)
    (hu : Inside (H.U t)) :
    ∃ e : Data N, HasDerivWithinAt (H.field - reference W)
      (Δ N ((H.field - reference W) t) +
        (relativeSource (H.field t) (reference W t) + e)) (Icc a b) t ∧
      ‖e‖ ≤ J * mesh N * C := by
  obtain ⟨e,hd,he⟩ := h.reference_rate hw hi hc
  have hh := (H.derivative hv ht hu).sub hd
  rw [sub_sub_eq_add_sub,add_sub_right_comm,relative_sub,add_assoc] at hh
  exact ⟨e,hh,he⟩

end KS.SpatialFlow.Local
