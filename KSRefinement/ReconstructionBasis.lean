import KSRefinement.ReconstructionCut
import KSRefinement.KernelCost

/-!
# Combined coarse and fluctuation input axes

Distances are measured between parent cells. The growth bound
counts all directions, offsets and colors on each cell.
-/
noncomputable section
namespace KS.Tile.Box
open KS.Flat KS.Axial KS.Grid KS.Cover Decay Block Cube ShellChart
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R : ℝ}
variable {p q : ChartData N T k}

open Real
abbrev InputAxis (N T k : ℕ) := Target N T ⊕ Source N T k

def inputPos (N T k : ℕ) : InputAxis N T k → Center N T :=
  Sum.elim (coarsePos N T) (finePos N T k)

def inputUnit (j : InputAxis N T k) : ChartData N T k :=
  Sum.elim (fun l => (Flat.unit l,0)) (fun l => (0,Flat.unit l)) j

theorem inputUnit_bound (j : InputAxis N T k) : ‖inputUnit j‖ ≤ 1 := by
  cases j <;> simp [inputUnit,Prod.norm_def,Flat.unit_norm]

theorem retain_kills (j : InputAxis N T k)
    (hj : R < dist (Flat.position z) (inputPos N T k j)) :
    retain k z R (inputUnit j) = 0 := by
  apply retain_zero
  rcases j with j|j
  · constructor
    · intro l hl
      have hn : l ≠ j := fun e => by subst l; exact (not_le_of_gt hj) hl
      simp [inputUnit,Flat.unit,Pi.single_apply,hn]
    exact fun _ _ => rfl
  constructor
  · exact fun _ _ => rfl
  intro l hl
  have hn : l ≠ j := fun e => by subst l; exact (not_le_of_gt hj) hl
  simp [inputUnit,Flat.unit,Pi.single_apply,hn]

theorem input_growth (k : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      GrowthAt (inputPos N T k) η D := by
  obtain ⟨C,hc,h⟩ := Flat.coarse_growth he
  obtain ⟨B,hb,g⟩ := Flat.fine_growth k he
  refine ⟨C+B,add_pos hc hb,?_⟩
  intro N T _ _ z
  rw [Fintype.sum_sum_type]
  exact add_le_add (h N T z) (g N T z)

theorem cell_diameter (u v : Center N T) : dist u v ≤ (max N T : ℕ) := by
  have hc {n : ℕ} [NeZero n] (x y : ZMod n) : cyclic x y ≤ (n:ℝ) := by
    unfold cyclic
    exact_mod_cast (ZMod.natAbs_valMinAbs_le (x-y)).trans (Nat.div_le_self _ _)
  have h₁ : (T:ℝ) ≤ (max N T : ℕ) := by exact_mod_cast le_max_right N T
  have h₂ : (N:ℝ) ≤ (max N T : ℕ) := by exact_mod_cast le_max_left N T
  exact max_le ((hc ..).trans h₁) (max_le ((hc ..).trans h₂) ((hc ..).trans h₂))

theorem radius_fits {i : ℕ} (hi : max N T ≤ i) {z u : Center N T}
    (hr : R ≤ dist z u) : Fits (i+1) (i+1) (R/2) := by
  have h := (hr.trans (cell_diameter z u)).trans (Nat.cast_le.mpr hi)
  constructor <;> push_cast <;> linarith

end KS.Tile.Box
