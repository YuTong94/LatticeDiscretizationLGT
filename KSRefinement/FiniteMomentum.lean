import KSRefinement.MagneticPlane
import Mathlib.Algebra.Group.AddChar

/-!
# Principal momenta and aliases of periodic characters

Each character of the coarse torus defines a momentum in the real
zone used by the saddle estimate. Every microscopic alias has the
same restriction to the coarse anchors.
-/
noncomputable section
namespace KS.Modes
open Grid (Point direction project site project_site project_add)
open Cover (Site step)
open Fiber (Dir Momentum Alias)
open Strip (center character plane)
open SlabTime (Recurrent)
open Real

abbrev Characters (G : Type) [AddCommGroup G] := AddChar G ℂ
abbrev Frequency (N T : ℕ) := Characters (Point N T)

theorem unit_norm {G : Type} [AddCommGroup G] [Finite G] (χ : Characters G) (x : G) :
    ‖χ x‖ = 1 := χ.norm_apply _

variable {N T M : ℕ}

def theta (χ : Frequency N T) : Momentum := fun i => (χ (direction N T i)).arg

theorem zone (χ : Frequency N T) (i : Dir) : |theta χ i| ≤ π :=
  Complex.abs_arg_le_pi _

theorem project_dirs (N T : ℕ) (x : Site) :
    project N T x = x 0 • direction N T 0 + x 1 • direction N T 1 +
      x 2 • direction N T 2 := by
  simp [project,direction,zsmul_eq_mul,Prod.smul_mk,Prod.mk_add_mk]

variable [NeZero N] [NeZero T]

theorem char_phase (χ : Frequency N T) (i : Dir) :
    Complex.exp (center (theta χ) i * Complex.I) = χ (direction N T i) := by
  have hh := Complex.norm_mul_exp_arg_mul_I (χ (direction N T i))
  have hn := unit_norm χ (direction N T i)
  rw [hn,Complex.ofReal_one,one_mul] at hh
  exact hh

theorem character_eq (χ : Frequency N T) (x : Site) :
    character (center (theta χ)) x = χ (project N T x) := by
  rw [project_dirs]
  simp only [character,Fin.prod_univ_three,char_phase,AddChar.map_add_eq_mul,
    AddChar.map_zsmul_eq_zpow]

theorem recurrent (χ : Frequency N T) :
    Recurrent N T (character (center (theta χ))) := by
  intro x y he
  rw [character_eq,character_eq,he]

variable [NeZero M]

def aliasChar (χ : Frequency N T) (m : Alias M) : Frequency (N*M) (T*M) where
  toFun z := plane (center (theta χ)) m (site z)
  map_zero_eq_one' := by
    have h := SlabTime.plane_recurrent (NeZero.pos M) (recurrent χ) m
    rw [h (show project (N*M) (T*M) (site 0) = project (N*M) (T*M) 0 by
      rw [project_site]; simp [project]; rfl),Strip.plane_zero]
  map_add_eq_mul' x y := by
    have h := SlabTime.plane_recurrent (NeZero.pos M) (recurrent χ) m
    rw [← Strip.plane_add]
    exact h (by rw [project_site,project_add,project_site,project_site])

theorem alias_apply (χ : Frequency N T) (m : Alias M) (x : Site) :
    aliasChar χ m (project _ _ x) = plane (center (theta χ)) m x :=
  (SlabTime.plane_recurrent (NeZero.pos M) (recurrent χ) m).sample x

theorem alias_coarse (χ : Frequency N T) (m : Alias M) (x : Site) :
    aliasChar χ m (project _ _ (M • x)) = χ (project N T x) := by
  rw [alias_apply,Strip.plane_coarse (NeZero.pos M),character_eq]

theorem alias_step (χ : Frequency N T) (m : Alias M) (i : Dir) :
    aliasChar χ m (project _ _ (step 0 i)) = Slab.phaseAt (theta χ) m i := by
  rw [alias_apply,SlabTime.phase_step,Strip.plane_zero,one_mul]

end KS.Modes
