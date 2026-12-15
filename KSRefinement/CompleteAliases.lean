import KSRefinement.GridExpansion
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Completeness of the alias expansion on every finite torus

Mathlib's character basis gives the coefficients of each direction.
Counting the aliases and using their distinctness reindexes the full
microscopic basis by the saddle fibers.
-/
noncomputable section
namespace KS.Modes
open Cover (Field Site Edge)
open Fiber (Dir Alias Links Vector eu)
open Grid (Point site project)
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

def amplitude (f : G → ℂ) (χ : Characters G) := (AddChar.complexBasis G).repr f χ

theorem synth_amplitude (f : G → ℂ) (z : G) :
    (∑ χ : Characters G, χ z * amplitude f χ) = f z := by
  have h := congrFun ((AddChar.complexBasis G).sum_repr f) z
  simp only [Fintype.sum_apply,Pi.smul_apply,smul_eq_mul,AddChar.complexBasis_apply] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun _ _ => mul_comm ..

variable {N T M : ℕ} [NeZero N] [NeZero T]

def coefficients (N T : ℕ) [NeZero N] [NeZero T] (A : Field)
    (χ : Frequency N T) : Vector := eu fun i =>
  amplitude (fun z : Point N T => (A (site z,i):ℂ)) χ

theorem expansion (N T : ℕ) [NeZero N] [NeZero T] {A : Field} (h : Flat.Periodic N T A) :
    CoarseExpansion (coefficients N T A) A := by
  rintro ⟨x,i⟩
  simp only [character_eq,coefficients,Fiber.eu_apply,synth_amplitude,h.sample]

theorem count (N T : ℕ) [NeZero N] [NeZero T] :
    Fintype.card (Frequency N T) = Fintype.card (Point N T) :=
  AddChar.card_eq

variable [NeZero M]

theorem waves_bijective : Function.Bijective (waves (N := N) (T := T) (M := M)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨waves_injective,?_⟩
  rw [Fintype.card_prod,count,count]
  simp only [Point,Wilson.Vertex,Fintype.card_prod,ZMod.card,Alias,Dir,
    Fintype.card_fun,Fintype.card_fin]
  ring

def full (N T M : ℕ) [NeZero N] [NeZero T] [NeZero M] (B : Field)
    (χ : Frequency N T) : Links M :=
  eu fun p => coefficients (N*M) (T*M) B (waves (χ,p.1)) p.2

theorem full_expansion {B : Field} (hb : Flat.Periodic (N*M) (T*M) B) :
    Expansion (full N T M B) B := by
  intro e
  rw [expansion _ _ hb e,← waves_bijective.sum_comp]
  simp only [character_eq,waves,alias_apply,full,Fiber.eu_apply]

end KS.Modes
