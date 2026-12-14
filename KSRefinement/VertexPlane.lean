import KSRefinement.MirrorFace

/-!
# A reflection through a coordinate vertex plane

The affine part is twice the coordinate of the plane. Reflection of a
box acts on its lower corner and transport of a tile event acts on the
whole field, with all oriented links included.
-/

noncomputable section
namespace KS
open Cover Axial Binary

structure Plane where
  dir : Fin 3
  atCoord : ℤ

namespace Plane
variable (P : Plane)

def signs : Signs := fun i => decide (i = P.dir)
def vector : Site := Pi.single P.dir (2*P.atCoord)
def point (x : Site) := P.vector + mirror P.signs x
def box (b : ℤ) (x : Site) := Tile.image P.signs P.vector x b
def reflect := act P.signs P.vector
def scale (n : ℕ) : Plane := ⟨P.dir,n*P.atCoord⟩

theorem box_apply (b : ℤ) (x : Site) (i : Fin 3) :
    P.box b x i = if i = P.dir then 2*P.atCoord - x i - b else x i := by
  simp only [box,Tile.image,vector,Tile.bias,Pi.add_apply,Pi.sub_apply,Pi.single_apply,signs,
    decide_eq_true_eq,mirror,sign]
  split <;> ring

theorem point_apply (x : Site) (i : Fin 3) :
    P.point x i = if i = P.dir then 2*P.atCoord - x i else x i := by
  simp only [point,vector,Pi.add_apply,Pi.single_apply,signs,mirror,sign,decide_eq_true_eq]
  split <;> ring

theorem box_involution (b : ℤ) (x : Site) : P.box b (P.box b x) = x := by
  funext i
  rw [box_apply,box_apply]
  split <;> omega

theorem vector_back : mirror P.signs P.vector = -P.vector := by
  funext i
  simp only [mirror,sign,signs,vector,Pi.single_apply,decide_eq_true_eq,Pi.neg_apply]
  split <;> simp

theorem involution (U : Links) : P.reflect (P.reflect U) = U := by
  unfold reflect act
  have h : translate P.vector (reverse P.signs (translate P.vector U)) =
      reverse P.signs (translate (mirror P.signs P.vector) (translate P.vector U)) := by
    rw [reverse_translation P.signs (mirror P.signs P.vector),mirror_involution]
  rw [h,reverse_involution,vector_back]
  funext e
  rcases e with ⟨x,i⟩
  simp [translate,shift_apply]

theorem bad_iff (d : ℝ) (c : Site) (U : Links) :
    P.reflect U ∈ Tile.bad d c ↔ U ∈ Tile.bad d (P.box 8 c) := by
  refine ⟨Tile.bad_act,fun h => ?_⟩
  have hh : P.reflect (P.reflect U) ∈ Tile.bad d (P.box 8 c) := by rwa [involution]
  have he : P.reflect U ∈ Tile.bad d (P.box 8 (P.box 8 c)) := Tile.bad_act hh
  rwa [box_involution] at he

theorem vector_scale (n : ℕ) : (P.scale n).vector = n • P.vector := by
  funext i
  simp only [vector,scale,Pi.smul_apply,Pi.single_apply]
  split <;> simp [nsmul_eq_mul]
  ring

theorem scale_box (n : ℕ) (b : ℤ) (x : Site) :
    (P.scale n).box (n*b) (n • x) = n • P.box b x := by
  funext i
  simp only [box_apply,scale,Pi.smul_apply]
  split <;> simp [nsmul_eq_mul]
  ring

theorem commutes (k : ℕ) (U : Links) :
    raw^[k] ((P.scale (2^k)).reflect U) = P.reflect (raw^[k] U) := by
  unfold reflect
  rw [vector_scale]
  exact raw_reflections P.signs k P.vector U

theorem measurable_reflect : Measurable P.reflect := by
  refine measurable_pi_iff.mpr fun e => ?_
  simp only [reflect,act,reverse,translate]
  split
  · exact (measurable_pi_apply _).inv
  exact measurable_pi_apply _

end Plane
end KS
