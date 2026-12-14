import KSRefinement.ConnectorRate
import KSRefinement.FlatSystem

/-!
# Real coordinates of the nonlinear endpoint and plaquette maps
-/
noncomputable section
namespace KS
open Cover Wilson Axial
open scoped Classical

namespace Flat

def componentL (i : Fin 3) : Q →L[ℝ] ℝ :=
  (2:ℝ) • innerSL ℝ (Hamiltonian.axisQ i)

theorem componentL_eq (i : Fin 3) (q : Q) : componentL i q = tangentCoord i q := rfl

theorem angle_rate {u : ℝ → SU2} {a : Q} (h : Block.Tangent u a) (i : Fin 3) :
    HasDerivAt (fun t => Cube.angle (u t) i) (componentL i a) 0 := by
  have hl : HasFDerivAt logQ (1 : Q →L[ℝ] Q) (u 0) := by
    rw [h.flat]
    exact logQ_deriv
  have hd := (componentL i).hasFDerivAt.comp_hasDerivAt 0 (hl.comp_hasDerivAt 0 h.rate)
  exact hd

def array {N T k : ℕ} (x : Source N T k → ℝ) : Cube.Coordinates :=
  Cube.inflate (N := N*2^k) (T := T*2^k) (s := 2^k) (fun e i => x (e,i))

def background (N T k : ℕ) (B : Links) (x : Source N T k → ℝ) : Links :=
  Cube.realize (2^k) B (array x)

def hard (N T k : ℕ) (B : Links) (x : Source N T k → ℝ) (e : Target N T) :=
  Cube.constraint k B (array x) (Grid.site e.1.1,e.1.2) e.2

def plaquettes (N T k : ℕ) (B : Links) (x : Source N T k → ℝ) (f : Faces N T k) :=
  Cube.angle (face (background N T k B x) (Grid.site f.1.1) f.1.2.1 f.1.2.2) f.2

variable {N T k : ℕ}

theorem array_eq (x : Source N T k → ℝ) (e : Edge) (i : Fin 3) :
    array x e i = extend (channel x i) e := by
  simp only [array,Cube.inflate,extend,liftGrid,includeFree,channel]
  split <;> rfl

theorem array_smul (x : Source N T k → ℝ) (t : ℝ) (e : Edge) :
    array (t • x) e = t • array x e := by
  funext i
  simp only [array,Cube.inflate,Pi.smul_apply,smul_eq_mul]
  split <;> simp

theorem array_zero : array (0 : Source N T k → ℝ) = 0 := by
  funext e i
  simp only [array,Cube.inflate]
  split <;> rfl

theorem background_zero (N T k : ℕ) (B : Links) :
    background N T k B 0 = Cube.reference (2^k) B := by
  rw [background,array_zero,Cube.realize_zero]

theorem reference_one (s : ℕ) : Cube.reference s 1 = 1 := by
  funext e
  simp [Cube.reference]

theorem base_one (N T k : ℕ) : background N T k 1 0 = 1 := by
  rw [background_zero,reference_one]

def field (x : Source N T k → ℝ) : Binary.Variation := fun e => Cube.embed (array x e)

theorem field_color (x : Source N T k → ℝ) (i : Fin 3) :
    (componentL i).toLinearMap ∘ field x = extend (channel x i) := by
  funext e
  change tangentCoord i (Cube.embed (array x e)) = _
  rw [Cube.embed_coord,array_eq]

theorem varies (x : Source N T k → ℝ) :
    Binary.Varies (fun t : ℝ => background N T k 1 (t • x)) (field x) := by
  have he : (fun t : ℝ => background N T k 1 (t • x)) =
      Binary.ray (field x) (fun e => Cube.embed_skew (array x e)) := by
    funext t e
    simp only [background,Cube.realize,array_smul,reference_one,Pi.one_apply,mul_one]
    apply Subtype.ext
    rw [Cube.rotate_val,map_smul]
    rfl
  rw [he]
  exact Binary.ray_varies _ _

end Flat
end KS
