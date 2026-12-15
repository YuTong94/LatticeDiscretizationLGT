import KSRefinement.ReconstructionNoise

/-!
# Pulling a finite pair of input fields to the cover

Both pullbacks have operator norm at most one. The fluctuation
pullback vanishes on the tree. Sampling it in the same period
recovers all free axes, including those in the outermost cells.
-/
noncomputable section
namespace KS.Tile.Box
open KS.Flat KS.Axial KS.Grid KS.Cover Decay Block Cube ShellChart
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R : ℝ}

def pullCoarse (z : Point N T) (x : Target N T → ℝ) : LogField :=
  ⟨fun c => x ((z + project N T c.1.1,c.1.2),c.2),memℓp_infty ⟨‖x‖,by
    rintro _ ⟨c,rfl⟩
    exact norm_le_pi_norm x _⟩⟩

theorem pullCoarse_norm (z : Point N T) (x : Target N T → ℝ) :
    ‖pullCoarse z x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_le (norm_nonneg x) fun _ => norm_le_pi_norm x _

def liftNoise (k : ℕ) (z : Point N T) (c : Component) : Edge :=
  ((2^k:ℕ) • site z + c.1.1,c.1.2)

def pullNoise (z : Point N T) (v : Source N T k → ℝ) : LogField :=
  ⟨fun c => array v (liftNoise k z c) c.2,memℓp_infty ⟨‖v‖,by
    rintro _ ⟨c,rfl⟩
    exact (norm_le_pi_norm _ _).trans (array_bound v _)⟩⟩

theorem pullNoise_norm (z : Point N T) (v : Source N T k → ℝ) :
    ‖pullNoise z v‖ ≤ ‖v‖ :=
  lp.norm_le_of_forall_le (norm_nonneg v) fun c =>
    (norm_le_pi_norm _ c.2).trans (array_bound v (liftNoise k z c))

theorem noiseIndex_project (z : Point N T) (i : Source N T k) :
    fineSite k z (noiseIndex z i).1.1 = i.1.val.1 := by
  let d := signedSite (pairRoot N T k i - z)
  let v := (2^k:ℕ) • d + residueAt k i.1.val.1
  have he := place_self (place k z v)
  rw [(place_split k z v).1,(place_split k z v).2] at he
  have hx : z + project N T (cell (2^k) v) = pairRoot N T k i := by
    rw [show cell (2^k) v = d + cell (2^k) (residueAt k i.1.val.1) from
      cell_add (by positivity) _ _,residue_cell,add_zero]
    unfold d
    rw [project_signed,add_sub_cancel]
  have hy : offset (2^k) v = residueAt k i.1.val.1 := by
    unfold v
    rw [offset_add,residue_offset]
  rw [hx,hy] at he
  exact he.symm.trans (place_self i.1.val.1)

theorem noise_pull (z : Point N T) (v : Source N T k → ℝ) :
    noise k z (pullNoise z v) = v := by
  funext i
  change array v (liftNoise k z (noiseIndex z i)) i.2 = v i
  have he : project (N*2^k) (T*2^k) (liftNoise k z (noiseIndex z i)).1 = i.1.val.1 :=
    noiseIndex_project z i
  simp only [array,inflate,he,show (liftNoise k z (noiseIndex z i)).2 = i.1.val.2 from rfl]
  rw [dif_neg i.1.property]

abbrev ChartData (N T k : ℕ) := (Target N T → ℝ) × (Source N T k → ℝ)

def pullData (k : ℕ) (z : Point N T) :
    ChartData N T k →L[ℝ] (LogField × LogField) :=
  LinearMap.mkContinuous
    { toFun := fun p => (pullCoarse z p.1,pullNoise z p.2)
      map_add' := by
        intro p q
        refine Prod.ext rfl (Subtype.ext (funext fun c => ?_))
        change array (p.2 + q.2) (liftNoise k z c) c.2 = _
        rw [array_add]
        rfl
      map_smul' := by
        intro t p
        refine Prod.ext rfl (Subtype.ext (funext fun c => ?_))
        change array (t • p.2) (liftNoise k z c) c.2 = _
        rw [array_smul]
        rfl }
    1 (fun p => by
      rw [one_mul]
      exact norm_prod_le_iff.mpr ⟨(pullCoarse_norm z p.1).trans (norm_fst_le p),
        (pullNoise_norm z p.2).trans (norm_snd_le p)⟩)

theorem pullData_norm (k : ℕ) (z : Point N T) (p : ChartData N T k) :
    ‖pullData k z p‖ ≤ ‖p‖ :=
  norm_prod_le_iff.mpr ⟨(pullCoarse_norm z p.1).trans (norm_fst_le p),
    (pullNoise_norm z p.2).trans (norm_snd_le p)⟩

end KS.Tile.Box
