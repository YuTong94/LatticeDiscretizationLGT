import KSRefinement.MicroscopicMultiplier
import KSRefinement.SlabModes
import KSRefinement.BlockSymbol
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-!
# Periodic cochains expanded into the coarse Fourier fibers

The amplitudes of the microscopic links are grouped by coarse
frequency. The fine curl acts by the raw circulation, and the
tent average acts by the constraint matrix of the same fiber.
-/
noncomputable section
namespace KS.Modes
open Cover (Site Edge Field step)
open Fiber (Dir Alias Links Vector)
open Grid (Point site)
open Strip (plane center character)
open Block (scaledCurl)
open Finset
open scoped Classical

variable {N T M : ℕ} [NeZero N] [NeZero T]

abbrev Index (N T M : ℕ) := Frequency N T × Alias M

def CoarseExpansion (v : Frequency N T → Vector) (A : Field) :=
  ∀ e : Edge, (A e:ℂ) = ∑ χ, character (center (theta χ)) e.1 * v χ e.2

def Expansion (X : Frequency N T → Links M) (B : Field) :=
  ∀ e : Edge, (B e:ℂ) = ∑ p : Index N T M,
    plane (center (theta p.1)) p.2 e.1 * X p.1 (p.2,e.2)

def cycle (X : Frequency N T → Links M) (i j : Dir) (p : Index N T M) :=
  Slab.circulation (theta p.1) (X p.1) p.2 i j

variable {X : Frequency N T → Links M} {v : Frequency N T → Vector} {A B : Field}

theorem Expansion.curl (h : Expansion X B) (x : Site) (i j : Dir) :
    (scaledCurl 1 B i j x : ℂ) =
      ∑ p : Index N T M, plane (center (theta p.1)) p.2 x * cycle X i j p := by
  unfold Expansion at h
  simp only [scaledCurl,Slab.derivative,Nat.cast_one,one_mul,Complex.ofReal_sub,h,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  simp only [cycle,Slab.circulation,Slab.raw,SlabTime.phase_step]
  ring

theorem Expansion.curl_real (h : Expansion X B) (i j : Dir) :
    scaledCurl 1 B i j = fun x => ∑ p : Index N T M,
      SlabTime.realWave (theta p.1) p.2 (cycle X i j p) x := by
  funext x
  simpa only [Complex.ofReal_re,Complex.re_sum,SlabTime.realWave,
    mul_comm (cycle X i j _)] using congrArg Complex.re (h.curl x i j)

theorem CoarseExpansion.unique {w : Frequency N T → Vector}
    (h : CoarseExpansion v A) (g : CoarseExpansion w A) : v = w := by
  have he (i : Dir) : (fun χ => v χ i) = (fun χ => w χ i) := by
    apply synth_injective (Function.injective_id (α := Frequency N T))
    funext z
    have hh := (h (site z,i)).symm.trans (g (site z,i))
    simpa only [character_eq,Grid.project_site,id_eq,synth] using hh
  funext χ
  exact PiLp.ext fun i => congrFun (he i) χ

variable [NeZero M]

def waves (p : Index N T M) := aliasChar p.1 p.2

theorem waves_injective : Function.Injective (waves (N := N) (T := T) (M := M)) :=
  alias_injective

theorem Expansion.curl_synth (h : Expansion X B) (i j : Dir) (z : Point (N*M) (T*M)) :
    synth waves (cycle X i j) z = (scaledCurl 1 B i j (site z) : ℂ) :=
  (h.curl _ i j).symm

theorem Expansion.block (h : Expansion X B) :
    CoarseExpansion (fun χ => Fiber.L M (theta χ) (X χ)) (Block.block M B) := by
  intro e
  rw [Block.block_real]
  unfold Expansion at h
  simp_rw [h]
  rw [Block.block_sum M e univ (fun p : Index N T M => fun d =>
    plane (center (theta p.1)) p.2 d.1 * X p.1 (p.2,d.2)),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro χ _
  rw [Fiber.L_apply,mul_sum]
  exact sum_congr rfl fun m _ =>
    Block.block_plane (NeZero.pos M) (theta χ) m (fun i => X χ (m,i)) e

theorem Expansion.constraint (h : Expansion X B) (g : CoarseExpansion v A)
    (he : Block.block M B = A) (χ : Frequency N T) : Fiber.L M (theta χ) (X χ) = v χ := by
  have hb := h.block
  rw [he] at hb
  exact congrFun (hb.unique g) χ

end KS.Modes
