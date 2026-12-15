import KSRefinement.ParameterWords

/-!
# Derivatives of the actual rooted contraction sum

At most four pairs occur in the retained coefficients. A common
bound on the joint tilt through order n+12 suffices for n background
derivatives after summing all words, with a subexponential majorant.
-/
noncomputable section
namespace KS
open Smooth Finset

theorem Smooth.Subexponential.sum {I : Type} {u : I → ℕ → ℝ}
    (s : Finset I) (h : ∀ j ∈ s, Subexponential (u j)) :
    Subexponential (fun i => ∑ j ∈ s, u j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (le_refl (0:ℝ))
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

namespace Shell
variable {E J X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J]
  [DecidableEq X] {v : ℕ → E × Row J → ℝ} {x : E} {n : ℕ} {C : ℝ}

def sourceCost (n : ℕ) (d C : ℝ) :=
  ∑ _m ∈ range 5, ∑ l ∈ range 4, wordSumCost (l+1) n d C

theorem source_cost {u v : ℕ → ℝ} (hu : Subexponential u) (hv : Subexponential v)
    (n : ℕ) : Subexponential (fun i => sourceCost n (u i) (v i)) := by
  unfold sourceCost
  refine Subexponential.sum (u := fun _ i => ∑ l ∈ range 4,
    wordSumCost (l+1) n (u i) (v i)) (range 5) (fun _ _ => ?_)
  exact Subexponential.sum (u := fun l i => wordSumCost (l+1) n (u i) (v i))
    (range 4) (fun l _ => word_sum_cost hu hv (l+1) n)

theorem loop_parameter_bound (hv : ∀ j, AtBound (n+12) (v j) (x,0) C)
    (hx : ‖x‖ ≤ 1) (d : ℕ) (p : J → X) (z : X) :
    AtBound n (fun y => loopSource p (fun j t => v j (y,t)) d z) x
      (sourceCost n (Fintype.card J) C) := by
  let F (m l : ℕ) (y : E) := ∑ w : PairWord J 5 (l+1),
    if p (w 0).1 = z then PairWord.contribution (fun j t => v j (y,t))
      (fun t => v m (y,t)) m w d else 0
  let D (l : ℕ) := wordSumCost (l+1) n (Fintype.card J) C
  refine AtBound.sum (u := fun m y => ∑ l ∈ range 4, F m l y) (s := range 5)
    (a := fun _ => ∑ l ∈ range 4, D l) (fun m _ => ?_)
  refine AtBound.sum (u := F m) (s := range 4) (a := D) (fun l hl => ?_)
  have hh : l < 4 := mem_range.mp hl
  exact word_sum (v := v) (l := l) (fun j => (hv j).lower (by omega)) hx m d p z

end Shell

namespace Tile.ShellChart
open Flat Axial Grid Block
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k : ℕ} (Q : ShellChart A k)

theorem source_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m d i x, ‖x‖ < s → ∀ z, AtBound n
      (fun y => Q.pairSource m (cubeInput i y) d z) x (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.tilt_derivatives hA (n+12)
  refine ⟨min a 1,lt_min ha zero_lt_one,_,Shell.source_cost (source_majorant k) hu n,?_⟩
  intro m d i x hx z
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  exact Shell.loop_parameter_bound (v := fun j => Q.cubeTilt m j i)
    (fun j => hp m j i x h₁) h₂.le d (pairRoot (i+1) (i+1) k) z

end Tile.ShellChart
end KS
