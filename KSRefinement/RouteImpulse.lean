import KSRefinement.SpatialQuadratic
import KSRefinement.RouteDiagonal

/-!
# Spatial support of a single fresh draw

All coefficient arrays use the same disjoint union of independent
axes. Projection to one shell costs no multiplicity in the rows.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}

omit [NeZero N] [NeZero T] in
theorem projectShell_self (p : Fin R.J) (x : R.Inputs) :
    R.projectShell p x p = x p := by
  simp only [projectShell,ContinuousLinearMap.pi_apply,ite_true,ContinuousLinearMap.proj_apply]

omit [NeZero N] [NeZero T] in
theorem projectShell_other (h : r ≠ p) (x : R.Inputs) :
    R.projectShell p x r = 0 := by
  simp only [projectShell,ContinuousLinearMap.pi_apply,ite_eq_right h,_root_.zero_apply]

omit [NeZero N] [NeZero T] in
theorem sum_projectShell (x : R.Inputs) : ∑ p, R.projectShell p x = x := by
  funext i
  rw [Finset.sum_apply,sum_eq_single i]
  · exact projectShell_self i x
  · exact fun j _ h => projectShell_other h.symm x
  · simp

omit [NeZero N] [NeZero T] in
theorem impulse_self (p : Fin R.J) (e : R.Axes p) :
    R.impulse ⟨p,e⟩ p = Flat.unit e := by
  funext i
  change Flat.unit (⟨p,e⟩ : R.Index) ⟨p,i⟩ = _
  simp [Flat.unit,Pi.single_apply]

omit [NeZero N] [NeZero T] in
theorem impulse_other (h : r ≠ p) (e : R.Axes p) :
    R.impulse ⟨p,e⟩ r = 0 := by
  funext a
  change Flat.unit (⟨p,e⟩ : R.Index) ⟨r,a⟩ = 0
  exact Pi.single_eq_of_ne (fun he => h (congrArg Sigma.fst he)) _

abbrev shellPos (R : Route N T n k) (p : Fin R.J) :=
  finePos (N*2^(R.L (p.val+1)).i) (T*2^(R.L (p.val+1)).i) (R.Delta p)

abbrev fieldPos (R : Route N T n k) (j : ℕ) :=
  coarsePos (N*2^(R.L j).i) (T*2^(R.L j).i)

abbrev jointPos (R : Route N T n k) (p : Fin R.J) :=
  inputPos (N*2^(R.L (p.val+1)).i) (T*2^(R.L (p.val+1)).i) (R.Delta p)

def area (R : Route N T n k) (p : Fin R.J) := R.spacing (p.val+1) ^ 2

omit [NeZero N] [NeZero T] in
theorem area_nonneg (R : Route N T n k) (p : Fin R.J) : 0 ≤ R.area p := sq_nonneg _

theorem impulse_family (R : Route N T n k) (p : Fin R.J) :
    Spatial.Family (R.shellPos p) (fun a => R.impulse a p) 1 (R.area p) := by
  refine ⟨zero_le_one,R.area_nonneg p,?_,?_⟩
  · intro e
    rw [Fintype.sum_sigma,sum_eq_single p]
    · simp [impulse_self,Flat.unit,Pi.single_apply,apply_ite abs]
    · intro i _ hi
      simp [impulse_other hi.symm]
    simp
  rintro ⟨i,e⟩
  rw [one_mul]
  by_cases hi : p = i
  · subst i
    rw [impulse_self]
    exact Spread.unit _ e
  rw [impulse_other hi]
  exact Spread.zero _ (R.area_nonneg _)

end KS.Tile.Route
