import KSRefinement.SupercellPattern

/-!
# The eight ordinary labels of a supercell

A supercell begins at an arbitrary tile of the current tiling.
Reflect all eight original labels together. Every current tile occurs
among their periodic copies, independently of the chosen shift.
-/

noncomputable section
namespace KS
open Grid Cover Torus Binary MeasureTheory

theorem Torus.Pattern.all {N T M L s : ℕ} {v : Site} {I : Type} [Countable I]
    {A : Point M L → I → Set (SpaceTime N T)}
    (h : ∀ k, Pattern v s (fun z => A z k)) :
    Pattern v s (fun z => {U | ∀ k, U ∈ A z k}) := by
  constructor
  · intro z
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => (h k).measurable z
  · intro z U V hUV
    exact forall_congr' fun k => (h k).depends _ _ _ hUV
  intro P z
  ext U
  exact forall_congr' fun k => Set.ext_iff.mp ((h k).copies P z) U

namespace Tile

def slot (a : Phase) (u : Site) (b : Phase) := origin a (u+anchor b)

theorem origin_mod (a : Phase) (u : Site) (i : Fin 3) : (4:ℤ) ∣ origin a u i := by
  rw [origin_apply]
  omega

theorem slot_fits (a : Phase) (u : Site) (b : Phase) :
    Fits 16 (origin a u) (slot a u b) := by
  intro i
  simp only [slot,origin_apply,Pi.add_apply,anchor]
  have := (b i).isLt
  omega

theorem slot_cover (a : Phase) (u t : Site) :
    ∃ (z : Site) (b : Phase), copy 16 (origin a u) (slot a u b) z = origin a t := by
  let z : Site := fun i => (t i-u i)/2
  let p : Site := fun i => if z i % 2 = 0 then (t i-u i)%2 else 1-(t i-u i)%2
  have hp (i : Fin 3) : 0 ≤ p i ∧ p i < 2 := by unfold p; split <;> omega
  let b : Phase := fun i => ⟨(p i).toNat,by have := hp i; omega⟩
  have hb (i) : anchor b i = p i := Int.toNat_of_nonneg (hp i).1
  refine ⟨z,b,?_⟩
  funext i
  simp only [copy,slot,origin_apply,Pi.add_apply,hb,p,z]
  norm_num
  split <;> omega

namespace Layout
variable {N T n : ℕ} (A : Layout N T)

theorem normal_partition (a : Phase) (u : Site) :
    Partition A (A.space*2) (A.time*2) 16 (origin a u) where
  even := A.even_cells
  positive := by decide
  divides := by decide
  origin := origin_mod a u
  width := by ring
  height := by ring

variable [NeZero N] [NeZero T]

def ordinary (a : Fin 8) (u : Site) (z : A.Cells) (k : Fin 8) : Fin (8*A.m) :=
  A.index.symm (A.number (phase a)
    (copy 16 (origin (phase a) u) (slot (phase a) u (phase k)) (site z)))

theorem ordinary_pattern (h : A.i ≤ n) (d : ℝ) (a : Fin 8) (u : Site) :
    Pattern (A.factor n • origin (phase a) u) (16*A.factor n)
      (fun z : A.Cells => {U | ∀ k, U ∈ A.event n d a (A.ordinary a u z k)}) := by
  apply Pattern.all
  intro k
  exact (A.normal_partition (phase a) u).event h
    ⟨u + anchor (phase k),rfl⟩ (slot_fits (phase a) u (phase k)) d

theorem ordinary_covers (a : Fin 8) (u : Site) (t : Fin (8*A.m)) :
    ∃ z k, A.ordinary a u (A.cellIndex z) k = t := by
  obtain ⟨x,b,hx⟩ := slot_cover (phase a) u (site (A.index t))
  obtain ⟨k,rfl⟩ := phase.surjective b
  let c := project (A.space*2) (A.time*2) x
  refine ⟨A.cellIndex.symm c,k,?_⟩
  let w := slot (phase a) u (phase k)
  let v := origin (phase a) u
  have H := A.normal_partition (phase a) u
  have he := copy_congr H.even (project_site c) 16 v w
  rw [← H.width,← H.height] at he
  have hw : Aligned (phase a) w := ⟨_,rfl⟩
  have ha (y : Site) := hw.copy H.origin H.divides y
  have hh := A.number_eq (ha (site c)) (ha x) he
  change copy 16 v w x = corner (phase a) (A.index t) at hx
  rw [hx,number_corner] at hh
  rw [ordinary,Equiv.apply_symm_apply]
  exact (congrArg A.index.symm hh).trans (Equiv.symm_apply_apply _ _)

omit [NeZero N] [NeZero T] in
theorem cell_width (h : A.i ≤ n) : N*2^n = A.space*2*(16*A.factor n) := by
  rw [A.scaled_width h]
  ring

omit [NeZero N] [NeZero T] in
theorem cell_height (h : A.i ≤ n) : T*2^n = A.time*2*(16*A.factor n) := by
  rw [A.scaled_height h]
  ring

end Layout
end Tile
end KS
