import KSRefinement.TileEvent

/-!
# Covering all plaquettes by the eight offset tilings

The lower endpoint in each coordinate is chosen so that the entire
unit interval lies in the inner cube. Projection preserves this test
even when the plaquette or the tile crosses a periodic boundary.
-/

noncomputable section
namespace KS.Tile
open Cover Axial Grid

abbrev Phase := Child 2

def origin (a : Phase) (x : Site) := 4 • anchor a + 8 • x

def corner {N T : ℕ} (a : Phase) (z : Point N T) := origin a (site z)

theorem origin_apply (a : Phase) (x : Site) (i : Fin 3) :
    origin a x i = 4*(a i).val + 8*x i := by
  simp only [origin,Pi.add_apply,Pi.smul_apply,anchor]
  norm_num [nsmul_eq_mul]

theorem choose_origin (x : Site) : ∃ a y, x ∈ cube (origin a y) 2 5 := by
  let k : Site := fun i => (x i - 2) / 4
  refine ⟨fun i => ⟨(k i % 2).toNat,by omega⟩,fun i => k i / 2,?_⟩
  intro i
  rw [origin_apply]
  simp only [k]
  omega

theorem square_inside {c x : Site} (h : x ∈ cube c 2 5) (i j : Fin 3) (hne : i ≠ j) :
    Square (innerCube c) x i j := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro b
  all_goals
    have hb := h b
    first
    | omega
    | simp only [step,Pi.add_apply,Pi.single_apply]
      split_ifs <;> subst_vars <;> omega

theorem locate (x : Site) (i j : Fin 3) (hne : i ≠ j) :
    ∃ a y, Square (innerCube (origin a y)) x i j := by
  obtain ⟨a,y,h⟩ := choose_origin x
  exact ⟨a,y,square_inside h i j hne⟩

variable {N T : ℕ} [NeZero N] [NeZero T]

theorem periodic_origin (a : Phase) (y : Site) :
    project (N*8) (T*8) (origin a y) =
      project (N*8) (T*8) (corner a (project N T y)) := by
  rw [corner,origin,origin,project_add,project_add,
    same_scale (project_site (project N T y)) 8]

theorem cover {d : ℝ} (hd : 0 < d) {U : Links} (hu : Repeats (N*8) (T*8) U)
    (h : U ∉ good d) : ∃ a, ∃ z : Point N T, U ∈ bad d (corner a z) := by
  simp only [good,Set.mem_ofPred_eq] at h
  push Not at h
  obtain ⟨x,i,j,he⟩ := h
  have hi : i ≠ j := by
    rintro rfl
    rw [face_same,cost_one] at he
    exact (not_le.mpr hd) he
  obtain ⟨a,y,hy⟩ := locate x i j hi
  exact ⟨a,project N T y,bad_periodic hu (periodic_origin a y) ⟨x,i,j,hy,he⟩⟩

theorem cover_iff {d : ℝ} (hd : 0 < d) {U : Links} (hu : Repeats (N*8) (T*8) U) :
    U ∉ good d ↔ ∃ a, ∃ z : Point N T, U ∈ bad d (corner a z) := by
  refine ⟨cover hd hu,?_⟩
  rintro ⟨a,z,h⟩
  exact Set.disjoint_left.mp (bad_disjoint d (corner a z)) h

end KS.Tile
