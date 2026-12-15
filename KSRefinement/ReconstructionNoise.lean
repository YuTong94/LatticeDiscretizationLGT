import KSRefinement.ParameterLinks
import KSRefinement.BoxFields

/-!
# Centered periodic sampling of normal coordinates

The fine coordinate label records a signed coarse displacement and
an offset inside that cell. This avoids a change of representative
when a free edge straddles the seam of the periodic lattice.
-/
noncomputable section
namespace KS.Tile.Box
open KS.Flat KS.Axial KS.Grid KS.Cover Decay Block Cube ShellChart
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R : ℝ}

def noiseIndex (z : Point N T) (i : Source N T k) : Component :=
  (((2^k:ℕ) • signedSite (pairRoot N T k i-z) + residueAt k i.1.val.1,i.1.val.2),i.2)

def noise (k : ℕ) (z : Point N T) : LogField →L[ℝ] (Source N T k → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w i => w (noiseIndex z i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun w => by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i =>
        lp.norm_apply_le_norm (by simp) w (noiseIndex z i))

theorem noise_norm (k : ℕ) (z : Point N T) (w : LogField) : ‖noise k z w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i =>
    lp.norm_apply_le_norm (by simp) w (noiseIndex z i)

omit [NeZero N] [NeZero T] in
theorem noise_copy (hy : Fits M P R) {i : Source N T k}
    (hi : dist (Flat.position z) (finePos N T k i) ≤ R) (y : Point M P) :
    noiseIndex y (copyAxis k z y i) = noiseIndex z i := by
  have hd : dist (Flat.position z) (Flat.position (pairRoot N T k i)) ≤ R := hi
  have he : residueAt k (copyAxis k z y i).1.val.1 = residueAt k i.1.val.1 :=
    (copyFine_parts k z y i.1.val.1).2
  rw [noiseIndex,pairRoot_copy,copy_signed hy hd,he]
  rfl

theorem noise_matches (k : ℕ) (hy : Fits M P R) (z : Point N T) (y : Point M P) (w : LogField) :
    Matches z y R (noise k z w) (noise k y w) :=
  fun _ hi => congrArg (fun j => w j) (noise_copy hy hi y).symm

end KS.Tile.Box
