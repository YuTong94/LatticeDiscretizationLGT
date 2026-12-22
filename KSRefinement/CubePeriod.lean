import KSRefinement.HardConstraint

/-!
# Cube coordinates on a periodic grid

Passing to a residue class at the fine scale determines the cube
offset exactly and the anchor modulo the coarse periods. This includes
paths meeting a periodic seam and representatives with negative entries.
-/
noncomputable section
namespace KS.Cube
open Cover Axial Grid

variable {s N T : ℕ}

theorem split_int (hs : 0 < s) {x y : ℤ} (h : (x : ZMod (N*s)) = (y : ZMod (N*s))) :
    ((x / s : ℤ) : ZMod N) = (y / s : ℤ) ∧ x % s = y % s := by
  obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hy : y = x + s * ((N:ℤ) * q) := by
    rw [Nat.cast_mul] at hq
    rw [← add_sub_cancel x y,show y - x = (s : ℤ) * ((N:ℤ) * q) by rw [hq]; ring]
  rw [hy,Int.add_mul_ediv_left _ _ (by omega),Int.add_mul_emod_self_left]
  simp

theorem split (hs : 0 < s) {x y : Site} (h : project (N*s) (T*s) x = project (N*s) (T*s) y) :
    project N T (cell s x) = project N T (cell s y) ∧ offset s x = offset s y := by
  have ht := split_int hs (x := x 0) (y := y 0) (N := T) (congrArg Prod.fst h)
  have ha := split_int hs (x := x 1) (y := y 1) (N := N) (congrArg (fun p => p.2.1) h)
  have hb := split_int hs (x := x 2) (y := y 2) (N := N) (congrArg (fun p => p.2.2) h)
  refine ⟨Prod.ext ht.1 (Prod.ext ha.1 hb.1),?_⟩
  funext i
  fin_cases i
  · exact ht.2
  · exact ha.2
  exact hb.2

theorem frame_period (hs : 0 < s) {U : Links} (hu : Repeats (N*s) (T*s) U) :
    Period (N*s) (T*s) (frame s U) := by
  intro x y he
  obtain ⟨ha,ho⟩ := split hs he
  have hv : project (N*s) (T*s) (origin s x - origin s y) = 0 := by
    rw [project_sub,origin,origin,same_scale ha,sub_self]
  have hp := Binary.translate_path (origin s x - origin s y) (origin s y) (offset s y) U
  rw [hu.translate hv,sub_add_cancel] at hp
  rw [frame,frame,ho,hp]

theorem fixed_period (hs : 0 < s) {U : Links} (hu : Repeats (N*s) (T*s) U) :
    Repeats (N*s) (T*s) (fixed s U) := by
  intro x y he i
  have hv := frame_period hs hu
  have ht : project (N*s) (T*s) (step x i) = project (N*s) (T*s) (step y i) := by
    rw [project_step,he,project_step]
  simp only [fixed,Axial.gauge,hv _ _ he,hv _ _ ht,hu _ _ he]

theorem ref_period (hs : 0 < s) {B : Links} (hb : Repeats N T B) :
    Repeats (N*s) (T*s) (reference s B) := by
  intro x y he i
  obtain ⟨ha,ho⟩ := split hs he
  simp only [reference,crosses,ho,hb _ _ ha]
  congr 1

def PeriodicCoords (N T : ℕ) (Z : Coordinates) : Prop :=
  ∀ x y, project N T x = project N T y → ∀ i, Z (x,i) = Z (y,i)

theorem coords_period (hs : 0 < s) {U B : Links} (hu : Repeats (N*s) (T*s) U)
    (hb : Repeats N T B) : PeriodicCoords (N*s) (T*s) (coords s U B) := by
  intro x y h i
  simp only [coords,displacement,fixed_period hs hu _ _ h,ref_period hs hb _ _ h]

theorem realize_period (hs : 0 < s) {B : Links} {Z : Coordinates} (hb : Repeats N T B)
    (hz : PeriodicCoords (N*s) (T*s) Z) : Repeats (N*s) (T*s) (realize s B Z) := by
  intro x y h i
  simp only [realize,hz _ _ h,ref_period hs hb _ _ h]

theorem constraint_period {k : ℕ} {B : Links} {Z : Coordinates} (hb : Repeats N T B)
    (hz : PeriodicCoords (N*2^k) (T*2^k) Z) : PeriodicCoords N T (constraint k B Z) := by
  have hp := Repeats.iterate Binary.translate_raw (realize_period (by positivity) hb hz)
  intro x y h i
  simp only [constraint,hp _ _ h,hb _ _ h]

end KS.Cube
