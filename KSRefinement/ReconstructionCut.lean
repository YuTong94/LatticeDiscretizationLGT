import KSRefinement.ReconstructionPatch

/-!
# Truncating the chart inputs about one output cell
-/
noncomputable section
namespace KS.Tile.Box
open KS.Flat KS.Axial KS.Grid KS.Cover Decay Block Cube ShellChart
open scoped Classical
set_option synthInstance.maxSize 2048

section
variable {I : Type} [Fintype I]

def keep (P : I → Prop) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x i => if P i then x i else 0
      map_add' := by intro x y; funext i; by_cases h : P i <;> simp [h]
      map_smul' := by intro t x; funext i; by_cases h : P i <;> simp [h] }
    1 (fun x => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
      change ‖if P i then x i else (0:ℝ)‖ ≤ ‖x‖
      split
      · exact norm_le_pi_norm x i
      simp)

theorem keep_apply (P : I → Prop) (x : I → ℝ) (i : I) :
    keep P x i = if P i then x i else 0 := rfl

theorem keep_norm (P : I → Prop) (x : I → ℝ) : ‖keep P x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
  rw [keep_apply]
  split
  · exact norm_le_pi_norm x i
  simp

end
variable {N T k : ℕ} [NeZero N] [NeZero T] {z : Point N T} {R : ℝ}
  {p : ChartData N T k}

def retain (k : ℕ) (z : Point N T) (R : ℝ) : ChartData N T k →L[ℝ] ChartData N T k :=
  (keep (fun j => dist (Flat.position z) (coarsePos N T j) ≤ R)).prodMap
    (keep (fun j => dist (Flat.position z) (finePos N T k j) ≤ R))

theorem retain_norm (k : ℕ) (z : Point N T) (R : ℝ) (p : ChartData N T k) :
    ‖retain k z R p‖ ≤ ‖p‖ :=
  norm_prod_le_iff.mpr ⟨(keep_norm _ p.1).trans (norm_fst_le p),
    (keep_norm _ p.2).trans (norm_snd_le p)⟩

theorem retain_agrees (z : Point N T) (R : ℝ) (p : ChartData N T k) :
    DataAgrees z R p (retain k z R p) := by
  constructor
  · intro j hj
    exact (ite_eq_left hj).symm
  intro j hj
  exact (ite_eq_left hj).symm

theorem retain_zero (h : DataAgrees z R p 0) : retain k z R p = 0 := by
  apply Prod.ext
  · funext j
    change (if dist (Flat.position z) (coarsePos N T j) ≤ R then p.1 j else 0) = 0
    split
    · exact h.1 j ‹_›
    rfl
  funext j
  change (if dist (Flat.position z) (finePos N T k j) ≤ R then p.2 j else 0) = 0
  split
  · exact h.2 j ‹_›
  rfl

end KS.Tile.Box
