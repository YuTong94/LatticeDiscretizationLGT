import KSRefinement.WilsonLinearization

/-!
# Restriction of the local equation to each torus

The log rate in physical time has one inverse mesh from the log
and two from the Wilson evolution. The velocity is left trivialized.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable (x : Vertex N) (f : Data N) (a b : Arm) (i : Fin 2) (o : Component)

omit [NeZero N] in
theorem at_patch (c : Fin 3) :
    atLink a b i (patch x f) c = f (i,c) (x + (dir N a - dir N b)) := rfl

omit [NeZero N] in
theorem link_patch :
    link a b i (mesh N • patch x f) = (links f (x + dir N a - dir N b) i : Quat) := by
  rw [link,map_smul,links]
  congr 2
  funext c
  rw [Pi.smul_apply,at_patch,smul_eq_mul,add_sub_assoc]

omit [NeZero N] in
theorem curl_patch :
    curl b (mesh N • patch x f) = flux (links f) (x-dir N b) := by
  rw [curl,link_patch,link_patch,link_patch,link_patch,flux,square_eq]
  simp only [dir,add_zero,show ∀ v w : Vertex N, x+v-w=x-w+v by intros; abel]
  rfl

omit [NeZero N] in
theorem prev_patch :
    prev i (mesh N • patch x f) = bwd (links f) x i (flux (links f)) := by
  rw [prev,link_patch,curl_patch,bwd,carry_back]
  simp only [dir,add_zero]

omit [NeZero N] in
theorem speed_patch :
    speed i (mesh N • patch x f) = velocity (links f) i x := by
  simp only [speed,prev_patch,curl_patch,velocity,speedX,speedY,dir,sub_zero]

theorem first_patch :
    fderiv ℝ (law o) 0 (patch x f) = generator N (f o) x := by
  rw [law_first]
  rcases o with ⟨i,c⟩
  fin_cases i <;>
    simp [dTotal,dSpeed,dCurl,div,at_patch,dir,generator,SpatialHeat.line,increment,move_apply,
      sub_eq_add_neg] <;> abel

def omega (f : Data N) (x : Vertex N) := embed (div none (mesh N • patch x f))

omit [NeZero N] in
theorem omega_skew : star (omega f x) = -omega f x := embed_skew _

omit [NeZero N] in
theorem div_shift : div a (mesh N • patch x f) =
    div none (mesh N • patch (x+dir N a) f) := by
  rw [map_smul,map_smul]
  congr 1
  funext c
  simp [div,at_patch,dir,sub_eq_add_neg,add_assoc]

omit [NeZero N] in
theorem total_patch :
    total i (mesh N • patch x f) =
      (velocity (links f) i x + omega f x) * (links f x i : Quat) -
      (links f x i : Quat) * omega f (x+axis i) := by
  rw [total,speed_patch,link_patch,div_shift x f (some i)]
  simp only [dir,add_zero,sub_zero,omega]

def rate (f : Data N) : Data N := fun o x => (N:ℝ)^3 * law o (mesh N • patch x f)

omit [NeZero N] in
theorem rate_apply : rate f o x = (N:ℝ)^3 *
    fderiv ℝ (Axial.component o.2) (links f x o.1)
      ((velocity (links f) o.1 x + omega f x) * (links f x o.1 : Quat) -
        (links f x o.1 : Quat) * omega f (x + axis o.1)) := by
  rw [rate,law,total_patch,link_patch]
  simp only [dir,add_zero,sub_zero]

theorem laplace_apply :
    (N:ℝ)^3 * (mesh N * fderiv ℝ (law o) 0 (patch x f)) = Δ N f o x := by
  rw [first_patch]
  change _ = (N:ℝ)^2 * generator N (f o) x
  have h : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mesh]
  field_simp
  ring

end KS.SpatialFlow.Local
