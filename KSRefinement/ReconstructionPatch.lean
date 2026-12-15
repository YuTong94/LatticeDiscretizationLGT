import KSRefinement.ReconstructionRectangle

/-!
# Locality after pulling rectangular inputs to a centered cube

Distances of the original inputs are bounded by the cover distances.
No lower bound on the rectangular periods is needed for this step.
-/
noncomputable section
namespace KS.Tile.Box
open KS.Flat KS.Axial KS.Grid KS.Cover Decay Block Cube ShellChart
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R : ℝ}
variable {p q : ChartData N T k}

def DataAgrees (z : Point N T) (R : ℝ) (p q : ChartData N T k) : Prop :=
  (∀ j, dist (Flat.position z) (coarsePos N T j) ≤ R → p.1 j = q.1 j) ∧
  (∀ j, dist (Flat.position z) (finePos N T k j) ≤ R → p.2 j = q.2 j)

theorem DataAgrees.coarse (h : DataAgrees z R p q) (e : Edge) (he : (size e.1:ℝ) ≤ R) :
    angles (pullCoarse z p.1) e = angles (pullCoarse z q.1) e := by
  have hd := dist_project N T (site z+e.1) (site z)
  rw [project_add,project_site,add_sub_cancel_left,dist_comm] at hd
  funext j
  exact h.1 ((z + project N T e.1,e.2),j) (hd.trans he)

theorem DataAgrees.noise (h : DataAgrees z R p q) (c : Component)
    (hc : (size (cell (2^k) c.1.1):ℝ) ≤ R) :
    pullNoise z p.2 c = pullNoise z q.2 c := by
  change array p.2 (liftNoise k z c) c.2 = array q.2 (liftNoise k z c) c.2
  simp only [array,inflate]
  split
  · rfl
  next hfree =>
    exact h.2 (⟨_,hfree⟩,c.2) ((fineSite_dist k z c.1.1).trans hc)

omit [NeZero N] [NeZero T] in
theorem noiseIndex_size (z : Point N T) (i : Source N T k) :
    (size (cell (2^k) (noiseIndex z i).1.1):ℝ) =
      dist (Flat.position z) (finePos N T k i) := by
  rw [noiseIndex,cell_add (by positivity),residue_cell,add_zero]
  exact signed_dist _ _

theorem DataAgrees.matches (h : DataAgrees z R p q) (hy : Fits M P R) (y : Point M P) :
    Matches y y R (Box.noise k y (pullNoise z p.2)) (Box.noise k y (pullNoise z q.2)) := by
  intro i hi
  exact (h.noise (noiseIndex y i) ((noiseIndex_size y i).trans_le hi)).trans
    (noise_matches k hy y y (pullNoise z q.2) i hi)

end KS.Tile.Box
