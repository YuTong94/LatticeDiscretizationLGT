import KSRefinement.AdjustedReplay
import KSRefinement.PeriodicDomain

/-!
# Reindexing a connection at a physical level

The fine grid of a grouped step is written in product form in the
coordinate calculation. These linear maps return to the original
periods and keep the cover representative unchanged.
-/
noncomputable section
namespace KS.Reconstruction
open Flat Axial KS.Grid Trial Cover Real Tile Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P n i l j k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {S : Block.Schedule} {A : Block.Interaction S}

abbrev Connection (N T i : ℕ) := Target (N*2^i) (T*2^i) → ℝ

def regrid (N T M P : ℕ) [NeZero N] [NeZero T] [NeZero M] [NeZero P] :
    (Target N T → ℝ) →L[ℝ] (Target M P → ℝ) :=
  ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj
    ((project N T (site e.1.1),e.1.2),e.2)

theorem regrid_self (v : Target N T → ℝ) : regrid N T N T v = v := by
  funext e
  change v ((project N T (site e.1.1),e.1.2),e.2) = _
  rw [project_site]

theorem regrid_read (hn : N = M) (ht : T = P) (v : Target N T → ℝ) (d : Fin 3) :
    liftGrid (channel (regrid N T M P v) d) = liftGrid (channel v d) := by
  subst M P
  rw [regrid_self]

theorem regrid_le (v : Target N T → ℝ) : ‖regrid N T M P v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e =>
    norm_le_pi_norm v ((project N T (site e.1.1),e.1.2),e.2)

theorem regrid_represents (hn : N = M) (ht : T = P) {v : Target N T → ℝ}
    {U : Links} (h : RepresentsAngles U v) : RepresentsAngles U (regrid N T M P v) := by
  subst M P
  rw [regrid_self]
  exact h

def toLevel (N T i l : ℕ) [NeZero N] [NeZero T] :
    (Output (N*2^l) (T*2^l) (i-l) → ℝ) →L[ℝ] Connection N T i :=
  regrid _ _ _ _

theorem toLevel_le (v : Output (N*2^l) (T*2^l) (i-l) → ℝ) :
    ‖toLevel N T i l v‖ ≤ ‖v‖ := regrid_le v

theorem toLevel_represents (hil : l ≤ i) {v : Output (N*2^l) (T*2^l) (i-l) → ℝ}
    {U : Links} (h : RepresentsAngles U v) : RepresentsAngles U (toLevel N T i l v) :=
  regrid_represents (Cube.side_factor N hil) (Cube.side_factor T hil) h

theorem color_cover_ext {v w : Target N T → ℝ}
    (h : ∀ d, liftGrid (channel v d) = liftGrid (channel w d)) : v = w := by
  apply channel_ext
  intro d
  rw [← read_lift (channel v d),h,read_lift]

end KS.Reconstruction
