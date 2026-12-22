import KSRefinement.WilsonCarry

/-!
# The negative Wilson gradient is the covariant difference of plaquette fluxes

The curvature at a vertex is based at the lower left corner. The neighboring
curvature is parallel transported along the shared coordinate direction.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ}
variable (U : Config N) (x : Vertex N) (i j : Fin 2)

def face := half (embed U) x i j * star (half (embed U) x j i)

def square := face U x 0 1

def flux := (square U x).im

theorem square_eq : square U x =
    (U x 0 : Quat)*(U (x+axis 0) 1 : Quat)*star ((U x 1 : Quat)*(U (x+axis 1) 0 : Quat)) :=
  rfl

theorem square_holonomy : square U x = (holonomy U (rectangle x 1 1) : Quat) := by
  rw [← transport_embed,cell]
  rfl

theorem square_unit : square U x ∈ unitary Quat := by
  rw [square_holonomy]
  exact (holonomy U _).property

theorem square_norm : ‖square U x‖ = 1 := by
  rw [square_holonomy,Block.norm_unit]

theorem face_flip : face U x j i = star (face U x i j) := by
  rw [face,face,star_mul,star_star]

theorem near_face : near (embed U) x i j * star (U x i : Quat) = star (face U x i j) := by
  rw [← face_flip,near,face,half,half,star_mul,mul_assoc]
  rfl

theorem far_face :
    far (embed U) x i j * star (U (x+axis j) i : Quat) = carry (U x j)⁻¹ (face U x i j) := by
  rw [carry_back,face,far,half,half,star_mul]
  change star (U x j : Quat) * half (embed U) x i j * star (U (x+axis j) i : Quat) =
    star (U x j : Quat) * (half (embed U) x i j *
      (star (U (x+axis j) i : Quat) * star (U x j : Quat))) * (U x j : Quat)
  simp only [mul_assoc,Unitary.star_mul_self_of_mem (U x j).property,mul_one]

theorem staple_face : (staple (embed U) x i j * star (U x i : Quat)).im =
    carry (U (x-axis j) j)⁻¹ (face U (x-axis j) i j).im - (face U x i j).im := by
  have he := far_face U (x-axis j) i j
  rw [sub_add_cancel] at he
  rw [staple,add_mul,near_face,he,Quaternion.im_add,Quaternion.im_star,carry_im,add_comm,← sub_eq_add_neg]

abbrev Section (N : ℕ) := Vertex N → Quat

def fwd (F : Section N) := carry (U x i) (F (x + axis i))
def bwd (F : Section N) := carry (U (x-axis i) i)⁻¹ (F (x - axis i))

theorem fwd_bwd (F : Section N) :
    carry (U x i) (bwd U (x+axis i) i F) = F x := by
  rw [bwd,show x+axis i-axis i=x by abel,carry_cancel]

def speedX := bwd U x 1 (flux U) - flux U x
def speedY := flux U x - bwd U x 0 (flux U)

theorem force_X : force U (x,0) = speedX U x * (U x 0 : Quat) := by
  change staple (embed U) x 0 1 - ⟪(U x 0:Quat),staple (embed U) x 0 1⟫ • (U x 0:Quat) = _
  rw [project_left,staple_face]
  rfl

theorem force_Y : force U (x,1) = speedY U x * (U x 1 : Quat) := by
  change staple (embed U) x 1 0 - ⟪(U x 1:Quat),staple (embed U) x 1 0⟫ • (U x 1:Quat) = _
  rw [project_left,staple_face,face_flip U _ 0 1,face_flip U _ 0 1,Quaternion.im_star,
    Quaternion.im_star,carry_neg,neg_sub_neg]
  rfl

end KS.WilsonHeat
