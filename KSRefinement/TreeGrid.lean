import KSRefinement.CubeTree
import KSRefinement.TorusSlices

/-!
# Tree gauge fixing on spacetime fields

Both periods are multiples of the cube side. The finite grid map
lifts pointwise to the covering gauge and is itself a spacetime
gauge transformation, including on temporal bonds.
-/
noncomputable section
namespace KS.Cube
open Axial Cover Grid Torus

variable {N T s : ℕ}

def gridFix (s : ℕ) (U : SpaceTime N T) := sample N T (fixed s (lift U))
def gridFrame (s : ℕ) (U : SpaceTime N T) := Grid.restrict N T (frame s (lift U))
def isTree (s : ℕ) (e : Bond N T) := Tree s (site e.1,e.2)

theorem grid_cont (N T s : ℕ) : Continuous (gridFix (N := N) (T := T) s) :=
  (continuous_sample N T).comp ((fixed_cont s).comp continuous_lift)

theorem period_of_dvd (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) (U : SpaceTime N T) :
    Period N T (frame s (lift U)) := by
  obtain ⟨n,rfl⟩ := hn
  obtain ⟨t,rfl⟩ := ht
  revert U
  rw [mul_comm s n,mul_comm s t]
  intro U
  exact frame_period hs (repeats U)

theorem isTree_of_project (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    {x y : Site} (h : project N T x = project N T y) (i : Fin 3) :
    Tree s (x,i) ↔ Tree s (y,i) := by
  obtain ⟨n,rfl⟩ := hn
  obtain ⟨t,rfl⟩ := ht
  rw [mul_comm s n,mul_comm s t] at h
  exact tree_period hs h _

variable [NeZero N] [NeZero T]

theorem grid_gauge (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) (U : SpaceTime N T) :
    gridFix s U = spacetimeGauge (gridFrame s U) U := by
  have he : Grid.lift (spacetimeGauge (gridFrame s U) U) = fixed s (lift U) := by
    rw [lift_gauge,gridFrame,extend_restrict (period_of_dvd hs hn ht U)]
    rfl
  rw [gridFix,← he,sample_lift]

theorem grid_lift (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) (U : SpaceTime N T) :
    Grid.lift (gridFix s U) = fixed s (lift U) := by
  rw [grid_gauge hs hn ht,lift_gauge,gridFrame,extend_restrict (period_of_dvd hs hn ht U)]
  rfl

theorem chart_site (U : SpaceTime N T) (e : Bond N T) :
    (chart N T).read U e = lift U (site e.1,e.2) := by
  simp only [lift,project_site]
  rfl

theorem chart_tree (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    (U : SpaceTime N T) (e : Bond N T) (he : isTree s e) :
    (chart N T).read (gridFix s U) e = 1 := by
  rw [chart_site,grid_lift hs hn ht]
  exact tree_fixed hs _ _ he

theorem pack_frame_congr (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    {X Y : Bond N T → Wilson.SU2} (he : ∀ i, isTree s i → X i = Y i) :
    frame s (lift ((chart N T).pack X)) = frame s (lift ((chart N T).pack Y)) := by
  apply frame_congr hs
  rintro ⟨x,i⟩ hi
  have ht' : isTree s (project N T x,i) :=
    (isTree_of_project hs hn ht (project_site _) i).mpr hi
  change (chart N T).read ((chart N T).pack X) (project N T x,i) =
    (chart N T).read ((chart N T).pack Y) (project N T x,i)
  rw [(chart N T).read_pack,(chart N T).read_pack]
  exact he _ ht'

end KS.Cube
