import KSRefinement.WilsonLogChart

/-!
# Physical log equation of the moving Wilson path

The reference in the gauge equation is zero for the initial smoothing
interval. Later it will be the physical log of a comparison path.
The reference enters the rate through a term linear in its divergence.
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
variable {g : Data N} {B C : ℝ}

def divergence (g : Data N) (x : Vertex N) : Quat := (N:ℝ)^2 • omega g x

def gaugeRate (f g : Data N) : Data N := fun o x =>
  (N:ℝ) * fderiv ℝ (Axial.component o.2) (links f x o.1)
    (divergence g x * (links f x o.1 : Quat) -
      (links f x o.1 : Quat) * divergence g (x+axis o.1))

def relative (f g : Data N) : Data N := rate f - gaugeRate f g

omit [NeZero N] in
theorem omega_sub (f g : Data N) (x : Vertex N) :
    omega (f-g) x = omega f x - omega g x := by
  simp only [omega,map_sub,smul_sub]

omit [NeZero N] in
theorem relative_apply (f g : Data N) (o : Component) (x : Vertex N) :
    relative f g o x = (N:ℝ) * fderiv ℝ (Axial.component o.2) (links f x o.1)
      ((N:ℝ)^2 • ((velocity (links f) o.1 x + omega (f-g) x) * (links f x o.1 : Quat) -
        (links f x o.1 : Quat) * omega (f-g) (x+axis o.1))) := by
  rw [relative,Pi.sub_apply,Pi.sub_apply,rate_apply,gaugeRate,divergence,divergence,
    smul_mul_assoc,mul_smul_comm,← smul_sub,map_smul,map_smul,omega_sub,omega_sub]
  simp only [add_mul,sub_mul,mul_sub,map_sub,map_add,smul_eq_mul]
  ring

omit [NeZero N] in
theorem relative_zero (f : Data N) : relative f 0 = rate f := by
  ext o x
  rw [relative_apply,sub_zero,rate_apply,map_smul,smul_eq_mul]
  ring

omit [NeZero N] in
theorem relative_self (f : Data N) (o : Component) (x : Vertex N) :
    relative f f o x = (N:ℝ) * fderiv ℝ (Axial.component o.2) (links f x o.1)
      ((N:ℝ)^2 • (velocity (links f) o.1 x * (links f x o.1 : Quat))) := by
  rw [relative_apply,sub_self]
  simp only [omega,map_zero,smul_zero,add_zero,mul_zero,sub_zero]

omit [NeZero N] in
theorem coord_deriv {Y : ℝ → Config N} {x : Vertex N} {i : Fin 2} {q : Quat}
    (h : HasDerivWithinAt (fun u => (Y u x i : Quat)) q s t) (c : Fin 3) :
    HasDerivWithinAt (fun u => coord (Y u) (i,c) x)
      ((N:ℝ) * fderiv ℝ (Axial.component c) (Y t x i) q) s t :=
  ((((Axial.component_smooth c 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t h)).const_mul (N:ℝ)

theorem Framed.derivative (H : Framed V X a b)
    (hv : Evolves V ((N:ℝ)^2) a) (ht : t ∈ Icc a b) (hi : Inside (H.U t)) :
    HasDerivWithinAt H.field (relative (H.field t) (X t)) (Icc a b) t := by
  refine hasDerivWithinAt_pi.mpr fun o => hasDerivWithinAt_pi.mpr fun x => ?_
  rw [relative_apply,show links (H.field t) = H.U t from hi.inverse]
  exact coord_deriv (Y := H.U) (H.link_deriv hv ht x o.1) o.2

theorem Framed.parabolic (H : Framed V 0 a b)
    (hv : Evolves V ((N:ℝ)^2) a) (ht : t ∈ Icc a b) (hi : Inside (H.U t)) :
    HasDerivWithinAt H.field (Δ N (H.field t) + nonlinear (H.field t)) (Icc a b) t := by
  rw [← rate_split,← relative_zero]
  exact H.derivative hv ht hi

end KS.SpatialFlow.Local
