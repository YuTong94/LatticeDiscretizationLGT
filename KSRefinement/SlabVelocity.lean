import KSRefinement.SlabResponse

/-!
# Bounding the velocity and magnetic field along the quadratic path

If the endpoint curls have small first differences, the Newton
correction is small in the same weight. For affine fields both
inhomogeneous terms vanish.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site)

variable {w : Site → ℝ} {A D c : ℝ} {B : Flux} {E : Velocity}

theorem Bound.add {F : Type} [SeminormedAddCommGroup F] {X Y : Site → F}
    (hx : Bound w A X) (hy : Bound w D Y) : Bound w (A+D) (X+Y) := by
  intro x
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx x) (hy x))

theorem Bound.mono {F : Type} [Norm F] {X : Site → F}
    (hx : Bound w A X) (hw : Weight w) (ha : A ≤ D) : Bound w D X :=
  fun x => (hx x).trans (mul_le_mul_of_nonneg_right ha (hw.nonneg x))

theorem adjoint_add (X Y : Flux) : adjoint (X+Y) = adjoint X + adjoint Y := by
  funext x
  simp only [adjoint,Pi.add_apply,add_sub_add_comm]
  rfl

theorem integrate_add (X Y : Velocity) : integrate (X+Y) = integrate X + integrate Y := by
  have he := integrate_sub (X+Y) Y
  rw [add_sub_cancel_right,eq_sub_iff_add_eq] at he
  exact he.symm

structure LocalData (w : Site → ℝ) (A : ℝ) (B : Flux) (E : Velocity) : Prop where
  weight : Weight w
  nonneg : 0 ≤ A
  initial : Bound w A (adjoint B)
  electric : Bound w A (curl E)

namespace LocalData

theorem integrated (h : LocalData w A B E) : Bound w A (integrate E) :=
  fun x => (J_le _).trans (h.electric x)

theorem source_bound (h : LocalData w A B E) (hc : Short c) :
    Bound w A (source c B E) := by
  have he : Bound w (A+4*A) (adjoint (field B E)) := by
    rw [field,adjoint_add]
    exact h.initial.add (adjoint_le h.weight h.nonneg h.integrated)
  exact (correction_le c he).mono h.weight (by
    linarith only [mul_le_mul_of_nonneg_right hc.sq h.nonneg,h.nonneg])

theorem equation (h : LocalData w A B E) (hc : Short c) :
    speed c B E = E + correction c (magnetic c B E) :=
  speed_eq hc h.weight h.nonneg (h.source_bound hc)

theorem mean_speed (h : LocalData w A B E) (hc : Short c) (x : Site) :
    mean (speed c B E x).1 = mean (E x).1 ∧ mean (speed c B E x).2 = mean (E x).2 := by
  rw [h.equation hc]
  simp [correction,mean_add,mean_smul]

theorem electric_error (h : LocalData w A B E) (hc : Short c) :
    Bound w (2*A) (speed c B E - E) := by
  rw [speed,add_sub_cancel_left]
  exact resolve_le hc h.weight h.nonneg (h.source_bound hc)

theorem magnetic_error (h : LocalData w A B E) (hc : Short c) :
    Bound w (17*A) (magnetic c B E - B) := by
  have hu : Bound w (8*(2*A)) (integrate (speed c B E - E)) :=
    fun x => (J_le _).trans (curl_le h.weight (mul_nonneg zero_le_two h.nonneg)
      (h.electric_error hc) x)
  rw [integrate_sub] at hu
  have hv := hu.add h.integrated
  rw [sub_add_cancel] at hv
  rw [magnetic,field,add_sub_cancel_left,show 17*A = 8*(2*A)+A by ring]
  exact hv

theorem velocity_bound (h : LocalData w A B E) (hc : Short c) (he : Bound w D E) :
    Bound w (2*A+D) (speed c B E) := by
  simpa only [sub_add_cancel] using (h.electric_error hc).add he

theorem magnetic_bound (h : LocalData w A B E) (hc : Short c) (hb : Bound w D B) :
    Bound w (17*A+D) (magnetic c B E) := by
  simpa only [sub_add_cancel] using (h.magnetic_error hc).add hb

end LocalData

theorem affine (c : ℝ) (hb : adjoint B = 0) (he : curl E = 0) :
    speed c B E = E ∧ magnetic c B E = B := by
  have hi : integrate E = 0 := by
    funext x
    simp only [integrate,he,Pi.zero_apply,map_zero]
  have hs : source c B E = 0 := by
    funext x
    simp [source,field,hi,correction,hb,pin,mean]
    all_goals right; ext; simp
  simp only [speed,hs,zero_response,add_zero,magnetic,field,hi,and_self]

end KS.SlabTime
