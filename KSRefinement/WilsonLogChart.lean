import KSRefinement.WilsonGaugePath
import KSRefinement.FiniteBarrier

/-!
# Chart persistence for moving gauges

Smallness of the physical field in mesh units prevents a first
exit through the boundary of the genuine logarithm chart.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set
variable {V : ℝ → Config N} {X : ℝ → Data N} {a b t : ℝ} {s : Set ℝ}
variable {U : Config N} {f : Data N} {ρ : ℝ}

structure Radius (ρ : ℝ) : Prop where
  pos : 0 < ρ
  unit : ρ ≤ 1
  margin : 3*ρ < Axial.Chart.width/8
  inverse : ∀ v : Color, ‖v‖ ≤ ρ → angle (rotate v) = v

theorem radius_exists : ∃ ρ, Radius ρ := by
  obtain ⟨r,hr,h⟩ := angle_rotate
  have := Axial.Chart.width_pos
  refine ⟨min (min (r/2) 1) (Axial.Chart.width/48),by positivity,
    (min_le_left ..).trans (min_le_right ..),?_,?_⟩
  · linarith only [this,min_le_right (min (r/2) 1) (Axial.Chart.width/48)]
  intro v hv
  exact h _ (hv.trans_lt (((min_le_left ..).trans (min_le_left ..)).trans_lt (half_lt_self hr)))

def Inside (U : Config N) : Prop := ∀ x i, Axial.gap (U x i) < Axial.Chart.width/8

theorem links_coord (h : ∀ x i, Axial.gap (U x i) ≤ Axial.Chart.width/8) :
    links (coord U) = U := by
  funext x i
  have he : (fun c => mesh N * coord U (i,c) x) = angle (U x i) := by
    funext c
    rw [coord,mesh,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
    rfl
  rw [links,he,rotate_angle (by linarith only [h x i,Axial.Chart.width_pos])]

theorem Inside.inverse (h : Inside U) : links (coord U) = U :=
  links_coord fun x i => (h x i).le

theorem link_size (f : Data N) (x : Vertex N) (i : Fin 2) :
    ‖(fun c : Fin 3 => mesh N * f (i,c) x)‖ ≤ mesh N * ‖f‖ := by
  have hm := mesh_pos N
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro c
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos hm]
  exact mul_le_mul_of_nonneg_left (at_le ..) hm.le

theorem links_short (f : Data N) : ShortLinks (links f) (3*‖f‖) := by
  intro x i
  refine (rotate_gap _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (link_size ..) (by norm_num)

theorem Radius.inside (hr : Radius ρ) (hf : mesh N * ‖f‖ ≤ ρ) : Inside (links f) := by
  intro x i
  exact (rotate_gap _).trans_lt
    ((mul_le_mul_of_nonneg_left ((link_size f x i).trans hf) (by norm_num)).trans_lt hr.margin)

theorem Radius.coord_links (hr : Radius ρ) (hf : mesh N * ‖f‖ ≤ ρ) : coord (links f) = f := by
  ext o x
  change (N:ℝ) * angle (rotate (fun c => mesh N * f (o.1,c) x)) o.2 = f o x
  rw [hr.inverse _ ((link_size f x o.1).trans hf),← mul_assoc,mesh,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_mul]

namespace Framed
variable (H : Framed V X a b)

theorem inside (hv : Evolves V ((N:ℝ)^2) a) (hr : Radius ρ) (hi : Inside (V a))
    (ht : t ∈ Icc a b) (hs : ∀ u ∈ Icc a t, mesh N * ‖H.field u‖ ≤ ρ) :
    Inside (H.U t) := by
  let F := fun u (j : Vertex N × Fin 2) => Axial.gap (H.U u j.1 j.2)
  have hc (j : Vertex N × Fin 2) : ContinuousOn (fun u => F u j) (Icc a t) := by
    have hd : ContinuousOn (fun u => (H.U u j.1 j.2 : Quat)) (Icc a b) :=
      fun _ hu => (H.link_deriv hv hu _ _).continuousWithinAt
    exact ((hd.sub continuousOn_const).norm).mono (Icc_subset_Icc_right ht.2)
  have h₀ (j : Vertex N × Fin 2) : F a j < Axial.Chart.width/8 := by
    rw [show F a j = Axial.gap (H.U a j.1 j.2) from rfl,H.initial]
    exact hi _ _
  have hm (u : ℝ) (hu : u ∈ Ioc a t)
      (he : ∀ v ∈ Icc a u, ∀ j, F v j ≤ Axial.Chart.width/8) (j : Vertex N × Fin 2) :
      F u j < Axial.Chart.width/8 := by
    have hi' := hr.inside (hs u ⟨hu.1.le,hu.2⟩)
    rw [field,links_coord (fun x i => he u (right_mem_Icc.mpr hu.1.le) (x,i))] at hi'
    exact hi' _ _
  exact fun x i => finite_barrier hc h₀ hm t (right_mem_Icc.mpr ht.1) (x,i)

end Framed
end KS.SpatialFlow.Local
